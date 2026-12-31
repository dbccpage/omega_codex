import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.BocksteinCap.ScalarCapProduct
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariantsMain
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.BocksteinCap
open Ch
open ArtinSoluble.Z.K (map_cob cob_map cob_cons)
variable {R M T P : Type} [CommRing R] {q k : ℕ} [AddCommGroup M] [DifferentialGrading M] [Module (Cyc R q) M] [AddCommGroup T] [DifferentialGrading T] [Module R T]
  [AddCommGroup P] [DifferentialGrading P] [Module R P] {red : M → T} {κ : T → T}

theorem htpy_of_any (hP : IsDifferentialGraded R P) (hT : IsDifferentialGraded R T) {e : ℤ} {f g : P → T} (hf : Deg e f) (hg : Deg e g) (h : P →ₗ[R] T)
    (eq : ∀ x, f x - g x = d (h x) + h (d x)) : Htpy R e f g := by
  obtain ⟨h', k⟩ := hP.exists_glue fun n => hT.part (n + (e + 1)) ∘ₗ h
  refine ⟨h', fun n x m => k n x m ▸ hT.part_mem _ _, hP.induct (fun n x m => ?_) fun x y a b => ?_⟩
  · rw [← hT.part_self (sub_mem (hf m) (hg m)), eq, k _ _ m, k _ _ (hP.d_mem m), map_add, LinearMap.comp_apply, LinearMap.comp_apply, hT.d_part]
    congr 3 <;> ring
  · rw [eq] at a b ⊢
    simp only [map_add]
    rw [add_add_add_comm, a, b, add_add_add_comm]

theorem bockstein_comp_homotopy_of_lifts [Module R M] [IsScalarTower R (Cyc R q) M] (h : IsRed R q red) (c : IsCyc R q) (b : IsIteratedBockstein R q red k κ) (hP : IsDifferentialGraded R P)
    {f : P →ₗ[R] T} (hf : IsHom 0 f) (g : ℕ → P →ₗ[R] M) (g0 : ∀ x, red (g 0 x) = f x) {f' : P → T} (gk : ∀ x, red (g k x) = f' x)
    (deg : Deg (-k) f') (rel : ∀ i < k, ∀ n : ℕ, ∀ x ∈ DifferentialGrading.X (M := P) n, d (g i x) - g i (d x) = (-1 : ℤ) ^ n • per R q i • g (i + 1) x) :
    Htpy R (-k) (κ ∘ f) f' := by
  have hκ := ((h.isHom_of_isIteratedBockstein c b).comp hf).cast (zero_add _)
  obtain ⟨red, rfl⟩ : ∃ r : M →ₗ[R] T, r = red :=
    ⟨⟨⟨red, h.add⟩, fun a x => by simpa only [algebraMap_smul, AlgHom.commutes, RingHom.id_apply] using h.smul (algebraMap R _ a) x⟩, rfl⟩
  obtain ⟨σ', -, s0, sk, hσ⟩ := b
  let σ (i) : T →ₗ[R] M := ⟨(σ' i).1, fun a x => ((σ' i).map_smulₛₗ a x).trans (algebraMap_smul _ _ _)⟩
  replace s0 (x) : red (σ 0 x) = x := congrFun s0 x
  replace sk (x) : red (σ k x) = κ x := congrFun sk x
  have rp (i x) : red (per R q i • x) = 0 := by rw [h.smul, c.aug_per, zero_smul]
  have l0 (e : P →ₗ[R] M) (z : ∀ x, red (e x) = 0) : ∃ u : P →ₗ[R] M, e = per R q 0 • u := by
    have : Module.Projective R M := by
      obtain ⟨s, hs⟩ := h.proj.out
      exact .of_split (s.restrictScalars R) ((Finsupp.linearCombination (Cyc R q) (id : M → M)).restrictScalars R) (LinearMap.ext hs)
    let s : M →ₗ[R] M := per R q 0 • .id
    obtain ⟨D, hD⟩ := Module.projective_lifting_property s.rangeRestrict ((.id - σ 0 ∘ₗ red : M →ₗ[R] M).codRestrict _ fun x =>
      (h.ker (x - σ 0 (red x)) (by simp [s0])).imp fun _ => Eq.symm) s.surjective_rangeRestrict
    refine ⟨D ∘ₗ e, LinearMap.ext fun x => ?_⟩
    have : per R q 0 • D (e x) = e x - σ 0 (red (e x)) := congrArg Subtype.val (LinearMap.congr_fun hD (e x))
    simp [this, z]
  have lift (i) (e : P →ₗ[R] M) (z : per R q i • e = 0) : ∃ u : P →ₗ[R] M, e = per R q (i + 1) • u := by
    have := h.proj
    choose y hy using fun x => c.exact (k := i) (x := e x) (LinearMap.congr_fun z x)
    obtain o | o : per R q (i + 1) = per R q 0 ∨ per R q (i + 1) = per R q 1 := by by_cases h : Even (i + 1) <;> simp [per, h]
    · exact o ▸ l0 e fun x => by rw [hy, rp]
    rw [o] at hy ⊢
    have inj : Function.Injective (per R q 1 • σ 0 : T →ₗ[R] M) := (injective_iff_map_eq_zero _).2 fun t z => by
      obtain ⟨y, e⟩ := c.exact (k := 1) (x := σ 0 t) z
      rw [← s0 t, e, rp]
    have eq (x) : (per R q 1 • σ 0 : T →ₗ[R] M) (red (y x)) = e x := by
      obtain ⟨w, hw⟩ := h.ker (σ 0 (red (y x)) - y x) (by simp [s0])
      rw [hy, LinearMap.smul_apply, ← sub_eq_zero, ← smul_sub, hw, smul_smul, mul_comm, c.per_mul 0, zero_smul]
    exact ⟨σ 0 ∘ₗ ⟨⟨fun x => red (y x), fun _ _ => inj (by simp only [map_add, eq])⟩, fun _ _ => inj (by simp only [map_smul, eq, RingHom.id_apply])⟩,
      LinearMap.ext fun x => (eq x).symm⟩
  obtain ⟨B, hB⟩ : ∃ B : Module.End (Cyc R q) (P →ₗ[R] M), ∀ u x, B u x = d (u (Fix.sgn R P x)) - u (d (Fix.sgn R P x)) := by
    obtain ⟨D, hD⟩ : ∃ D : M →ₗ[Cyc R q] M, ∀ x, D x = d x := ⟨⟨⟨d, map_add _⟩, h.up.d_smul⟩, fun _ => rfl⟩
    obtain ⟨E, hE⟩ : ∃ D : P →ₗ[R] P, ∀ x, D x = d x := ⟨⟨⟨d, map_add _⟩, hP.d_smul⟩, fun _ => rfl⟩
    exact ⟨⟨⟨fun u => (D.restrictScalars R ∘ₗ u - u ∘ₗ E) ∘ₗ Fix.sgn R P, fun _ _ => by ext; simp [add_sub_add_comm]⟩,
      fun _ _ => by ext; simp [smul_sub]⟩, by simp [hD, hE]⟩
  have sd : ∀ x, Fix.sgn R P (d x) = -d (Fix.sgn R P x) := hP.induct
    (fun n x m => by rw [Fix.sgn_apply hP m, Fix.sgn_apply hP (hP.d_mem m), Int.negOnePow_sub, map_zsmul]; simp)
    fun x y a b => by simp only [map_add, a, b, neg_add]
  have BB (u) : B (B u) = 0 := by ext; simp [hB, sd, hP.dd, h.up.dd]
  have step (i) (l : i < k) : B (σ i ∘ₗ f - g i) = per R q i • (σ (i + 1) ∘ₗ f - g (i + 1)) :=
    LinearMap.ext <| hP.induct (fun n x m => by
      obtain neg | pos := lt_or_ge n 0
      · rw [show x = 0 from (hP.neg n neg).le m, map_zero, map_zero]
      lift n to ℕ using pos
      have a : d (σ i (f x)) - σ i (d (f x)) = (-1 : ℤ) ^ n • per R q i • σ (i + 1) (f x) := hσ i n _ (hf.deg m)
      rw [hB, Fix.sgn_apply hP m, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_sub]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sub]
      rw [sub_sub_sub_comm, ← hf.comm, a, rel i l n x m, ← smul_sub, ← smul_sub, smul_smul, Int.coe_negOnePow_natCast, ← mul_pow]
      simp) fun x y a b => by rw [map_add, map_add, a, b]
  have key (i) (l : i ≤ k) : ∃ u w, σ i ∘ₗ f - g i = B u + per R q i • w := by
    induction i with
    | zero => exact ⟨0, by simpa using l0 (σ 0 ∘ₗ f - g 0) (by simp [s0, g0])⟩
    | succ i ih =>
      obtain ⟨u, w, e⟩ := ih (by omega)
      exact ⟨w, (lift i (σ (i + 1) ∘ₗ f - g (i + 1) - B w) (by rw [smul_sub, ← step i l, e]; simp [BB])).imp fun _ => sub_eq_iff_eq_add'.1⟩
  obtain ⟨u, w, e⟩ := key k le_rfl
  exact htpy_of_any hP h.down hκ.deg deg (red ∘ₗ u ∘ₗ Fix.sgn R P) fun x => by
    simpa [sk, gk, rp, hB, sd, h.hom.comm, ← sub_eq_add_neg] using congrArg (fun F : P →ₗ[R] M => red (F x)) e

variable (R q) in
def geom (m : ℕ) : Cyc R q := ∑ j ∈ .range m, MonoidAlgebra.of R _ (.ofAdd (j : ZMod q))

theorem geom_add (a b : ℕ) : geom R q (a + b) = geom R q a + MonoidAlgebra.of R _ (.ofAdd (a : ZMod q)) * geom R q b := by
  simp only [geom, Finset.sum_range_add, Nat.cast_add, ofAdd_add, map_mul, Finset.mul_sum]

theorem of_natCast (j : ℕ) : MonoidAlgebra.of R _ (Multiplicative.ofAdd (j : ZMod q)) = MonoidAlgebra.of R _ (Multiplicative.ofAdd 1) ^ j := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one]

theorem geom_self (c : IsCyc R q) : geom R q q = per R q 1 := by
  have : ∑ j ∈ .range q, (.X : Polynomial R) ^ j = (.X - 1) ^ (q - 1) := by
    obtain ⟨p, pr, ch, e, rfl⟩ := c
    nontriviality R
    have := Fact.mk pr
    have := (CharP.charP_iff_prime_eq_zero pr).2 ch
    refine (Polynomial.monic_X_sub_C (1 : R)).isRegular.2 ?_
    simp only [map_one, geom_sum_mul, pow_sub_one_mul (pow_ne_zero _ pr.ne_zero), sub_pow_char_pow, one_pow]
  simpa [geom, of_natCast, per, -MonoidAlgebra.of_apply] using
    congrArg (Polynomial.aeval (MonoidAlgebra.of R _ (Multiplicative.ofAdd (1 : ZMod q)))) this

theorem geom_div (c : IsCyc R q) (m : ℕ) : geom R q m = (m / q : ℕ) * per R q 1 + geom R q (m % q) := by
  have (a b : ℕ) : geom R q (q * a + b) = a * per R q 1 + geom R q b := by
    induction a with
    | zero => simp
    | succ a ih => rw [show q * (a + 1) + b = q + (q * a + b) by ring, geom_add, ih, geom_self c, ZMod.natCast_self, ofAdd_zero, map_one]; push_cast; ring
  rw [← this, Nat.div_add_mod]

def letter : List (Multiplicative (ZMod q)) → ℤ
  | [_] => 1
  | [u, v] => (v / u).toAdd.val
  | [u, v, w] => -(((v / u).toAdd.val + (w / v).toAdd.val) / q : ℕ)
  | _ => 0

variable (R) in
def bc : List (Multiplicative (ZMod q)) → Cyc R q
  | [u] => MonoidAlgebra.of R _ u
  | [u, v] => MonoidAlgebra.of R _ u * geom R q (v / u).toAdd.val
  | [u, v, w] => MonoidAlgebra.of R _ u * -(((v / u).toAdd.val + (w / v).toAdd.val) / q : ℕ)
  | _ => 0

theorem mul_compatibility (γ : Multiplicative (ZMod q)) (s) : bc R (List.map (γ * ·) s) = bc R s * MonoidAlgebra.of R _ γ := by
  rcases s with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩ <;> simp only [List.map, bc, mul_div_mul_left_eq_div, map_mul] <;> ring

theorem aug_bc_eq_letter (s) : Cyc.aug R q (bc R s) = letter s := by
  have (g : _) : Cyc.aug R q (MonoidAlgebra.of R _ g) = 1 := by simp [Cyc.aug]
  rcases s with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩ <;>
    simp only [bc, letter, geom, map_mul, map_sum, map_neg, map_natCast, this, Int.cast_neg, Int.cast_natCast] <;> simp

theorem neZero (c : IsCyc R q) : NeZero q := by obtain ⟨p, pr, -, e, rfl⟩ := c; exact ⟨pow_ne_zero _ pr.ne_zero⟩

theorem val_div [NeZero q] (u v w : Multiplicative (ZMod q)) : (w / u).toAdd.val = ((v / u).toAdd.val + (w / v).toAdd.val) % q := by
  simp [← ZMod.val_add]

theorem coboundary_cochain_formula (c : IsCyc R q) {i} (l : i < 2) (s : List (Multiplicative (ZMod q))) (h : s.length = i + 2) : 
    cob (bc R) s = (-1 : ℤ) ^ i • (per R q i * bc R s) := by
  have := neZero c
  have e (u v : Multiplicative (ZMod q)) : MonoidAlgebra.of R _ v = MonoidAlgebra.of R _ u * MonoidAlgebra.of R _ (.ofAdd ((v / u).toAdd.val : ZMod q)) := by
    rw [← map_mul, ZMod.natCast_zmod_val, ofAdd_toAdd, mul_div_cancel]
  interval_cases i
  · obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 h
    simp only [cob, bc, e u v, geom, of_natCast, per, Even.zero, if_true, pow_one]
    rw [mul_left_comm, mul_geom_sum]; ring
  · obtain ⟨u, v, w, rfl⟩ := List.length_eq_three.1 h
    have := geom_div c ((v / u).toAdd.val + (w / v).toAdd.val)
    rw [geom_add, ← val_div] at this
    simp only [cob, bc, e u v]
    linear_combination MonoidAlgebra.of R _ u * this

variable {Γ I A A' : Type} [Group Γ] [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module (Cyc R q) A'] {Φ : Sys R Γ I A} {Φ' : Sys (Cyc R q) Γ I A'}

theorem bockstein_comp_htpy_cap_product (h : IsRed R q red) (c : IsCyc R q) (b : IsIteratedBockstein R q red k κ) (le : k ≤ 2) {w} (hw : Inv Φ w) (v' : Φ'.Valid)
    (up : A →ₛₗ[algebraMap R (Cyc R q)] A') (θ : Γ → Multiplicative (ZMod q)) (t : I → Multiplicative (ZMod q)) (act : Φ'.act = Φ.act)
    (ht : ∀ γ i, t (Φ.act γ i) = θ γ * t i) (eqv : ∀ γ a, MonoidAlgebra.of R _ (θ γ) • up (Φ.ρ γ a) = Φ'.ρ γ (up a))
    (sub : ∀ s, ∀ a ∈ Φ.sub s, up a ∈ Φ'.sub s) (null : ∀ s, ∀ a ∈ Φ.null s, up a ∈ Φ'.null s)
    (lt : ∀ s : List I, s.length = k + 1 → w s = letter (s.map t)) {F : Φ'.Ch →ₗ[Cyc R q] M} (hF : IsHom 0 F) {f : Φ.Ch →ₗ[R] T} (hf : IsHom 0 f)
    (eq : ∀ s, ∀ a ∈ Φ.sub s, red (F (Φ'.of s (up a))) = f (Φ.of s a)) : Htpy R (-k) (κ ∘ f) (f ∘ cp Φ k w) := by
  obtain ⟨_, _⟩ : ∃ _ : Module R M, IsScalarTower R (Cyc R q) M := ⟨.compHom M (algebraMap R (Cyc R q)), .of_compHom R (Cyc R q) M⟩
  have v := hw.1
  let G (s a) := F (Φ'.of s (up a))
  have tw : IsTwistedInvariant₂ Φ (fun γ => MonoidAlgebra.of R _ (θ γ)) G := ⟨by simp [G], fun s γ r a b x k u le => by
    obtain rfl | ne := eq_or_ne u []
    · simp [G]
    have m := (k.mono v ne le).mem v
    obtain ⟨ha, hb, z, z1, z2, e⟩ := k
    have := Φ'.isCo_of.comb v' (γ := γ) (r := algebraMap R _ r) (x := MonoidAlgebra.of R _ (θ γ) • up x)
      ⟨sub _ _ ha, sub _ _ hb, _, sub _ _ z1, null _ _ z2, by rw [e, eqv, map_add, map_add, up.map_smulₛₗ]⟩ le
    rw [act, (Φ'.isCo_of.lin _).smul _ _ (sub _ _ m)] at this
    simpa only [F.map_add, F.map_smul, algebraMap_smul] using congrArg F this⟩
  have co := tw.isCo_cap v (c := fun s => bc R (s.map t)) fun γ s => by rw [← mul_compatibility]; simp [Function.comp_def, ht]
  have rd (i) (g : Φ.Ch →ₗ[R] Φ.Ch) (e : ∀ s ≠ [], ∀ a ∈ Φ.sub s, g (Φ.of s a) = capCo Φ.of i (fun s => (letter (s.map t) : R)) s a) (x) :
      red (Φ.desc (capCo G i fun s => bc R (s.map t)) x) = f (g x) := by
    have z : red 0 = 0 := by simpa using h.add 0 0
    induction x using Sys.Ch.ind' with
    | zero => simpa
    | add x y a b => simp only [map_add, h.add, a, b]
    | of s ne a m =>
      rw [(co i).desc_of m, e s ne a m]
      simp only [capCo, aw, h.smul, map_smul, aug_bc_eq_letter]
      obtain e | ⟨e, -⟩ := CapAux.faces i s
      · simp only [e, tw.1, z, Sys.of_nil, map_zero]
      · rw [eq _ _ (v.sub_anti e (List.take_subset _ _) m)]
  refine bockstein_comp_homotopy_of_lifts h c b v.isDifferentialGraded₂ hf (fun i => Φ.desc (capCo G i fun s => bc R (s.map t))) (rd 0 .id fun s ne a _ => ?_)
    (rd k _ fun s _ a m => by rw [cp, (hw.isCo k).desc_of m, capCo_congr (by simp) lt]) (by simpa using hf.deg.comp (hw.deg (g := k))) fun i l n x m => ?_
  · simp [capCo, aw, List.drop_length_sub_one ne, letter]
  induction m using AddSubgroup.closure_induction with
  | zero => simp
  | add x y _ _ a b => simp only [map_add, smul_add, ← a, ← b]; abel
  | neg x _ a => simp only [map_neg, smul_neg, ← a]; abel
  | mem x m =>
    obtain ⟨s, a, m, len, rfl⟩ := m
    rw [(co _).desc_of m, (co _).desc_of m, (co _).desc_d v m,
      d_capCo h.up tw.1 (fun u le => by rw [hF.comm, d_face v' (sub _ _ m) u le, map_cob]),
      capCo_congr (g := i + 1) tw.1 (c := cob _) (c' := fun s => (-1 : ℤ) ^ i • (per R q i * bc R (s.map t))) fun u e => by
        rw [← cob_map, coboundary_cochain_formula c (i := i) (by omega) _ (by simpa using e)], show s.length = n + 1 by omega, sub_add_cancel_left]
    simp only [capCo, aw, smul_assoc, mul_smul]
    rw [smul_smul, ← neg_smul, pow_add, mul_assoc, ← mul_pow]
    simp [pow_succ]

end ArtinAllFields.Zeta.BocksteinCap
