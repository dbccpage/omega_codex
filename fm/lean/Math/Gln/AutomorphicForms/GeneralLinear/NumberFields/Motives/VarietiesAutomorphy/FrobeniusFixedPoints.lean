import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.GraphIdeal

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open GaussianVarieties GaussianVarieties.Fibre GaussianCohomology RamanujanBound RamanujanBound.Variety Function GaussianFoundations.Laurent ClassSpace CorrespondenceSpace GaussianCohomology.Weil

section
variable {k K : Type} [Field k] {X : Variety k} [Field K] [Algebra k K] {P : Factor} {m : ℕ} (e : Embedded X (P.power m)) {B : Matrix P.Var P.Var ℤ}

theorem ncard_fixedB [IsAlgClosed K] {Y : Variety K} [Y.Projective] {ρ : Map Y X} (G : ρ.Ground (algebraMap k K))
    (lift : ∀ φ : X.A →ₐ[k] K, ∃ ψ : Y.A →ₐ[K] K, ∀ a, ψ (ρ.ring a) = φ a) {q : ℕ} {σ : Equiv.Perm (Fin m)} (Φ : Map Y Y) [Φ.Linear]
    (h : ∀ i j, Φ.ring (ρ.ring ((e.system i).val j)) = ∑ b, B j b • ρ.ring ((e.system (σ i)).val b) ^ q) (max : ∀ x ∈ Φ.fixed, IsMax x) :
    Φ.fixed.ncard = (twistedB K P q B σ).ncard := by
  have mem (i j) := ρ.map_mem ((e.system i).mem j)
  let res (φ : Y.A →ₐ[K] K) : X.A →ₐ[k] K := ⟨φ.toRingHom.comp ρ.ring, by simp [G.commutes]⟩
  have scale {φ ψ : Y.A →ₐ[K] K} {c : Fin m → K} (h : ∀ i j, ψ (ρ.ring ((e.system i).val j)) = c i * φ (ρ.ring ((e.system i).val j))) (g) :
      ∃ n : Fin m → ℕ, ∀ a ∈ Y.deg g, ψ a = (∏ i, c i ^ n i) * φ a := by
    obtain ⟨g, rfl⟩ := G.bijective.2 g
    exact ⟨fun i => (e.degree.symm g i).toNat, fun a m => G.deg_induction m (fun a m => map_eq_prod_mul e (φ := res φ) (ψ := res ψ) h m)
      (fun _ _ a => by simp [a, mul_left_comm]) fun _ _ a b => by simp [a, b, mul_add]⟩
  have rel (φ : Y.A →ₐ[K] K) : Y.irr ≤ RingHom.ker φ ↔ ∃ i, (fun j => φ (ρ.ring ((e.system i).val j))) = 0 := by
    have := RingHom.ker_isPrime (res φ)
    have p := (RingHom.ker_isPrime φ).isRadical
    exact .trans ⟨fun l => Ideal.map_le_iff_le_comap.1 (G.irr_le.trans (p.radical_le_iff.2 l)), fun l => ρ.irr_le.trans (p.radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 l))⟩
      ((e.irr_le_iff (P := RingHom.ker (res φ))).trans (exists_congr fun _ => funext_iff.symm))
  have (y : Fin m → P.points K) : ∃ v : Y.Coords K, ∀ i j, v.eval (ρ.ring ((e.system i).val j)) = (y i).1.rep j := by
    obtain ⟨φ, eq⟩ := lift (e.desc (MvPolynomial.aeval fun v => (y v.1).1.rep v.2) (Blocks.ideal_le_ker fun i f m => by simpa using (y i).2 f m))
    have (i : Fin m) (j : P.Var) : φ (ρ.ring ((e.system i).val j)) = (y i).1.rep j := (eq _).trans (by simp [Embedded.system])
    exact ⟨⟨φ, fun l => ((rel φ).1 l).elim fun i z => (y i).1.rep_nonzero ((funext (this i)).symm.trans z)⟩, this⟩
  choose v hv using this
  have fix (y) : (v y).pt ∈ Φ.fixed ↔ y ∈ twistedB K P q B σ := (v y).mem_zeros.trans ⟨fun H i => exists_mul_of_minors (y i).1.rep_nonzero fun a b => by
      simpa only [map_sub, map_mul, h, map_pow, map_sum, map_zsmul, ← zsmul_eq_mul, ← hv, sub_eq_zero] using H _ (Ideal.subset_span ⟨_, _, mem i a, _, mem i b, rfl⟩),
    fun H => (Ideal.span_le (I := RingHom.ker (v y).eval)).2 <| by
      choose c H using H
      rintro _ ⟨g, a, ha, b, hb, rfl⟩
      obtain ⟨n, s⟩ := scale (φ := (v y).eval) (ψ := (v y).eval.comp Φ.alg) (c := c)
        (fun i j => by
          rw [hv, ← H]
          exact (congrArg (v y).eval (h i j)).trans (by simp only [map_sum, map_zsmul, map_pow, hv, ← zsmul_eq_mul])) g
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_mul, show (v y).eval (Φ.ring a) = _ from s a ha, show (v y).eval (Φ.ring b) = _ from s b hb]
      ring⟩
  refine (Set.BijOn.ncard_eq (f := fun y => (v y).pt) ⟨fun y => (fix y).2, fun y _ z _ eq => ?_, fun p m => ?_⟩).symm
  · obtain ⟨χ, H⟩ := Coords.pt_eq_iff.1 eq
    refine funext fun i => Subtype.ext ?_
    rw [← (y i).1.mk_rep, ← (z i).1.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨_, funext fun j => by rw [Pi.smul_apply, ← hv, ← hv]; exact (H _ _ (mem i j)).symm⟩
  obtain ⟨w, rfl⟩ := Point.exists_coords (max p m)
  have ne (i) : (fun j => w.eval (ρ.ring ((e.system i).val j))) ≠ 0 := fun z => w.relevant ((rel _).2 ⟨i, z⟩)
  choose c hc using fun i => Projectivization.exists_smul_eq_mk_rep K _ (ne i)
  let y (i) : P.points K := ⟨.mk K _ (ne i), fun f m => (Count.aeval_rep (P.homogeneous m) _).2 <|
    (MvPolynomial.comp_aeval_apply _ (res w.eval).toIntAlgHom f).symm.trans (by rw [e.aeval_system i f m, map_zero])⟩
  have eq : (v y).pt = w.pt := by
    have (s : Y.Form) : s.val ∈ (v y).pt.ideal ↔ s.val ∈ w.pt.ideal := by
      obtain ⟨n, H⟩ := scale (φ := w.eval) (ψ := (v y).eval) (c := (c ·)) (fun i j => (hv y i j).trans (congr_fun (hc i) j).symm) s.deg
      rw [Coords.mem_pt _ s.mem, Coords.mem_pt _ s.mem, H _ s.mem]
      simp [Finset.prod_eq_zero_iff]
    exact le_antisymm (le_of_forms fun s => (this s).1) (le_of_forms fun s => (this s).2)
  exact ⟨y, (fix y).1 (eq ▸ m), eq⟩

variable (K) in
theorem trace_twistedB [IsAlgClosed K] {R : Type} [OpField R] [Algebra k R] [Algebra K R] [IsScalarTower k K R] (p : ℕ) [Fact p.Prime] [CharP k p] {n d : ℕ} (pos : n ≠ 0)
    [X.IsSmooth] (pure : X.PureDim d) {Ψ : Map X X} [Ψ.Linear] (tw : IsTw e (p ^ n) B Ψ) (σ) {y : ClassSpace X R} {r : ℝ} (nil : IsNilpotent (y - r • 1)) :
    trace (graph ((e.permute σ).comp Ψ) ⊚ mult y) = r * (twistedB K P (p ^ n) B σ).ncard := by
  set Φ := (e.permute σ).comp Ψ
  have : CharP K p := charP_of_injective_algebraMap' k p
  have sq := (Map.extendMap_toExtend (Φ.comp (X.extendMap K))).symm
  have h (i j) : (Φ.baseChange K).ring ((X.extendMap K).ring ((e.system i).val j)) = ∑ b, B j b • (X.extendMap K).ring ((e.system (σ i)).val b) ^ p ^ n := by
    simp only [← map_pow, ← map_zsmul, ← map_sum]
    exact congr(($sq.symm).ring _).trans (congrArg (X.extendMap K).ring ((congrArg Ψ.ring (e.permute_system σ i j)).trans (tw (σ i) j)))
  have pow (a : (X.extend K).A) : ∃ b, (Φ.baseChange K).ring a = b ^ p ^ n := by
    obtain ⟨D, mem⟩ := exists_eq_pow p n (Φ.baseChange K).alg
    refine (mem a).1 <| TensorProduct.inductionOn a (fun c a => ?_) fun _ _ => D.add_mem
    obtain ⟨f, rfl⟩ := e.surjective a
    rw [← mul_one c, ← one_mul (e.reduce f), ← Algebra.TensorProduct.tmul_mul_tmul]
    refine D.mul_mem (D.algebraMap_mem c) (show (X.extendMap K).ring (e.reduce f) ∈ D from ?_)
    induction f using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.algHom_C, Map.Linear.commutes]; exact D.algebraMap_mem _
    | add _ _ a b => rw [map_add, map_add]; exact D.add_mem a b
    | mul_X _ v a => rw [map_mul, map_mul]; exact D.mul_mem a ((mem _).2 ⟨_, (h v.1 v.2).trans (sum_zsmul_pow K p n _ _).symm⟩)
  have two := Nat.one_lt_pow pos (Fact.out : p.Prime).one_lt
  have g := ground_extend K X
  have s : ∀ a, OpHom.id R (algebraMap k R a) = algebraMap K R (algebraMap k K a) := IsScalarTower.algebraMap_apply k K R
  have c : (X.extendMap K).Changes (OpHom.id R).toRingHom := g.changes _ s
  let T : ClassSpace X R →+* ClassSpace (X.extend K) R := .mk' ⟨⟨change (X.extendMap K) (OpHom.id R).toRingHom, change_one c⟩, change_mul c⟩ (map_add (change _ _))
  rw [← ncard_fixedB e g (fun φ => ⟨AlgHom.liftEquiv k K X.A K φ, fun a => one_smul K (φ a)⟩) _ h fun _ => isMax_fixed pow two, ← trace_change g s, change_comp g g g s, change_graph g g s _ (Φ.baseChange K) sq, change_mult g s]
  exact trace_eq_ncard pow two (pure.extend K) (by simpa [change_one c] using show IsNilpotent (change _ _ _) from nil.map T)

theorem intersection_eq_mul_ncard_twisted {R : Type} [OpField R] [Algebra k R] [X.IsSmooth] {r s : ℝ} {n d p : ℕ} (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] [Algebra K R] [IsScalarTower k K R]
    [Fact p.Prime] [CharP k p] (pos : n ≠ 0) (pure : X.PureDim d) {Ψ : Map X X} [Ψ.Linear] (tw : IsTw e (p ^ n) B Ψ) {σ} {x y : ClassSpace (X.prod X) R} :
    Carried ((Map.id X).pair (e.permute σ⁻¹)) x r → Carried ((Map.id X).pair Ψ) y s → x ⬝ y = r * s * (twistedB K P (p ^ n) B σ).ncard := by
  rintro ⟨v, a, rfl⟩ h
  obtain ⟨w, nil, eq⟩ := h.mul (y := pull (X.fst X) v) (s := r) (a.imp fun n z => by simpa using congr(pull (X.fst X) $z))
  have inv (σ τ) (h : σ * τ = 1) : ((Map.id X).prodMap (e.permute τ)).comp ((Map.id X).prodMap (e.permute σ)) = .id _ := by
    simp [Map.prodMap, ← Maps.comp_assoc (e.permute τ), e.permute_inv σ τ h, -Maps.comp_assoc, Maps.comp_assoc _ (X.snd X)]
  rw [mul_comm r, ← trace_twistedB K e p pos pure tw σ nil, ← graph_mult, comp_mult, mul_dot, mul_comm _ y, ← eq, ← comp_Δ (CorrespondenceSpace.graph _), CorrespondenceSpace.graph_comp,
    push_eq_pull (inv σ σ⁻¹ (by simp)) (inv _ _ (by simp)), ← dot_push, Δ_dot, ← CorrespondenceSpace.graph_comp, ← graph_mult, ← CorrespondenceSpace.comp_assoc, graph_comp_graph]

end

variable {P : Factor} {p : Nat.Primes} {B : Matrix P.Var P.Var ℤ}

def tw (B : Matrix P.Var P.Var ℤ) (j : ℕ) (x : P.Var → ZModAlgebraicClosure p) (a : P.Var) : ZModAlgebraicClosure p := ∑ b, (B a b : ZModAlgebraicClosure p) * x b ^ p.1 ^ j

theorem tw_tw (B B' : Matrix P.Var P.Var ℤ) (i j : ℕ) (x : P.Var → ZModAlgebraicClosure p) : tw B i (tw B' j x) = tw (B * B') (j + i) x := funext fun a => by
  simp only [tw, ← zsmul_eq_mul, sum_zsmul_pow (ZModAlgebraicClosure p), sum_sum, ← pow_mul, pow_add]

theorem tw_smul (j : ℕ) (c : ZModAlgebraicClosure p) (x : P.Var → ZModAlgebraicClosure p) : tw B j (c • x) = c ^ p.1 ^ j • tw B j x := funext fun a => by
  simp [tw, mul_pow, Finset.mul_sum, mul_left_comm]

theorem tw_eq (j : ℕ) (x : P.Var → ZModAlgebraicClosure p) : tw B j x = fun a => ∑ b, B.map (Int.cast : ℤ → ZMod p.1) a b • x b ^ p.1 ^ j := by
  ext a; simp only [tw, Matrix.map_apply, Int.cast_smul_eq_zsmul, zsmul_eq_mul]

theorem ncard_twistedB (s : Stable P (B.map (Int.cast : ℤ → ZMod p.1))) {m : ℕ} (j : ℕ) (σ : Equiv.Perm (Fin m)) :
    ((twistedB (ZModAlgebraicClosure p) P (p.1 ^ j) B σ).ncard : ℂ) = Young.cyc (fun n => (cardFixedPointsTwistedFrobenius P p (B ^ n) (j * n) : ℂ)) σ := by
  have ne {x : P.Var → ZModAlgebraicClosure p} (n : x ≠ 0) : tw B j x ≠ 0 := fun z => n <| funext fun a => by
    have := sum_sum (B.map (Int.cast : ℤ → ZMod p.1)) (B.map (Int.cast : ℤ → ZMod p.1)) (x · ^ p.1 ^ j) a
    rw [tw_eq] at z
    simp only [s.sq, sum_one, show ∀ b, _ = (0 : ZModAlgebraicClosure p) from congrFun z, smul_zero, Finset.sum_const_zero] at this
    exact pow_eq_zero_iff (pow_ne_zero j p.2.ne_zero) |>.1 this.symm
  let f (x : P.points (ZModAlgebraicClosure p)) : P.points (ZModAlgebraicClosure p) := ⟨.mk _ _ (ne x.1.rep_nonzero), fun g k => (Count.aeval_rep (P.homogeneous k) _).2 <| by
    rw [tw_eq]
    exact s.aeval (fun g k => (MvPolynomial.comp_aeval_apply x.1.rep (iterateFrobenius (ZModAlgebraicClosure p) p j).toIntAlgHom g).symm.trans (by rw [x.2 g k, map_zero])) g k⟩
  have eq {x y} : f x = y ↔ ∃ c, ∀ a, tw B j x.1.rep a = c * y.1.rep a := by
    conv_lhs => rw [Subtype.ext_iff, ← y.1.mk_rep, Projectivization.mk_eq_mk_iff']
    simp [funext_iff, eq_comm]
  have it (n : ℕ) (x : P.points (ZModAlgebraicClosure p)) : ∃ c ≠ (0 : ZModAlgebraicClosure p), tw (B ^ n) (j * n) x.1.rep = c • (f^[n] x).1.rep := by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by ext a; simp [tw, Matrix.one_apply]⟩
    | succ n ih =>
      obtain ⟨c, c0, h⟩ := ih
      obtain ⟨d, k⟩ := (eq (x := f^[n] x)).1 rfl
      refine ⟨c ^ p.1 ^ j * d, mul_ne_zero (pow_ne_zero _ c0) fun z => ne (f^[n] x).1.rep_nonzero (funext fun a => by simp [k, z]), ?_⟩
      rw [pow_succ', mul_add, mul_one, ← tw_tw, h, tw_smul, iterate_succ_apply', mul_smul]
      exact congrArg _ (funext k)
  refine .trans (by simp only [eq]; rfl) ((Count.card_twisted f σ).trans (congrArg (Young.cyc · σ) (funext fun n => congrArg _ ?_)))
  refine congrArg Set.ncard (Set.ext fun x => ?_ : {x | f^[n] x = x} = _)
  obtain ⟨c, c0, h⟩ := it n x
  change _ ↔ ∃ c, ∀ a, tw (B ^ n) (j * n) x.1.rep a = c * x.1.rep a
  refine ⟨fun (k : _ = _) => ⟨c, fun a => by rw [h, k]; rfl⟩, fun ⟨d, k⟩ => Subtype.ext ?_⟩
  rw [← x.1.mk_rep, ← (f^[n] x).1.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨c⁻¹ * d, funext fun a => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← k, h, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c0]⟩

end GeneralLinearForms.Link.VarietiesAutomorphy
