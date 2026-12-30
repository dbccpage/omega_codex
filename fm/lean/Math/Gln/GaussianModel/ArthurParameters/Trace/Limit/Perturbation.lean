import Gln.GaussianModel.ArthurParameters.Trace.Limit.InfinitesimalPoint
import Gln.GaussianModel.ArthurParameters.Trace.Limit.ChartFamily
import Gln.GaussianModel.ArthurParameters.Trace.Limit.FieldExtension
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.PartialFrobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Function IsLocalRing RamanujanBound Variety Cut Cut.Jet Filter
variable {k K R S : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CommRing R] [Algebra k R] [CommRing S] {X B : Variety k} [X.Projective]
  [B.Projective] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]

def Flows (A : Word.Action ℤ B) (τ : K) (c : AddChar B.G K) (l y : B.A → K) : Prop := ∀ g n, ∀ u ∈ A.part (g, n), l u = τ ^ n * (c g * y u)

theorem exists_weights (A : Word.Action ℤ B) {g} (gen : B.Generated g) : ∃ N : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] [IsLocalRing R] (l : B.A →ₐ[k] R),
    B.irr.map l = ⊤ → ∃ n : ℤ, n.natAbs ≤ N ∧ ∃ u ∈ A.part (g, n), IsUnit (l u) := by
  obtain ⟨_, s, m, all⟩ := exists_forms_of_closed (X := B) (P := fun s => ∃ n, s.val ∈ A.part (g, n)) isClosed_univ fun x _ =>
    have ⟨n, a, m, no⟩ := A.exists_part_notMem (g := (g, 0)) (gen x); ⟨⟨_, a, A.part_le _ m⟩, no, -n, by simpa using m⟩
  choose n m using m
  refine (Finite.exists_le fun i => (n i).natAbs).imp fun N le R _ _ _ l top => ?_
  obtain ⟨x, h⟩ := exists_around top
  obtain ⟨i, no⟩ := all x trivial
  exact ⟨_, le i, _, m i, (h _).1 no⟩

theorem exists_bound (A : Word.Action ℤ B) (g) : ∃ N : ℤ, ∀ (K : Type) [Field K] (V : ValuationSubring K) [Algebra k V] (τ : V) (c) (l y : B.A →ₐ[k] V),
    τ.1 ≠ 0 → B.irr.map l = ⊤ → B.irr.map y = ⊤ → Flows A τ.1 c (l ·) (y ·) → ∀ n ≥ N, ∃ r : V, τ.1 ^ n = c g * r := by
  obtain ⟨a, b, -, p, -, q, rfl⟩ := B.exists_ample.choose_spec.exists_sub g
  obtain ⟨⟨M, p⟩, N, q⟩ := And.intro (exists_weights A p) (exists_weights A q)
  refine ⟨M + N, fun K _ V _ τ c l y ne hl hy h j le => ?_⟩
  obtain ⟨⟨m, _, u, mu, p⟩, n, _, v, mv, q⟩ := And.intro (p V l hl) (q V y hy)
  obtain ⟨⟨r, p⟩, s, q⟩ := And.intro p.exists_right_inv q.exists_right_inv
  obtain ⟨i, rfl⟩ := Int.le.dest (show n - m ≤ j by omega)
  refine ⟨τ ^ i * (l v * s) * (y u * r), mul_left_cancel₀ (zpow_ne_zero m ne) ?_⟩
  have p := congr(($p).1); have q := congr(($q).1); have e := c.map_add_eq_mul (a - b) b
  rw [← zpow_add₀ ne, show m + (n - m + i) = n + i by ring, zpow_add₀ ne]
  simp [h _ _ _ mu, h _ _ _ mv] at p q e ⊢
  linear_combination (-τ.1 ^ n * τ.1 ^ i) * (congr($p * $q) - τ.1 ^ m * y u * r * y v * s * e)

theorem exists_radius (A : Word.Action ℤ B) : ∃ N : ℕ, ∀ (K : Type) [Field K] [Algebra k K] (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (τ : V) (c)
    (l y l' : B.A →ₐ[k] V) (y' : B.A →ₐ[k] K), τ.1 ≠ 0 → B.irr.map l = ⊤ → B.irr.map y = ⊤ → Flows A τ.1 c (l ·) (y ·) → Flows A τ.1 c (l' ·) y' →
      (∀ a, τ ^ N ∣ l' a - l a) → ∀ a, ∃ r : V, y' a = y a + τ * r := by
  obtain ⟨S, top⟩ := Algebra.FiniteType.out (R := k) (A := B.A)
  choose C hC using exists_bound A
  obtain ⟨N, le⟩ := (S.eventually_all.2 fun a _ => (A.stack.O.degrees a).eventually_all.2 fun (d : B.G × ℤ) _ => eventually_ge_atTop (C d.1 + d.2 + 1).toNat).exists
  refine ⟨N, fun K _ _ V _ _ τ c l y l' y' ne hl hy p q near a => ?_⟩
  have add (a b) : (∃ r : V, y' a = y a + τ * r) → (∃ r : V, y' b = y b + τ * r) → ∃ r : V, y' (a + b) = y (a + b) + τ * r :=
    fun ⟨r, e⟩ ⟨s, f⟩ => ⟨r + s, by simp [e, f]; ring⟩
  refine Algebra.adjoin_induction (fun a m => ?_) (fun c => ⟨0, by simp [IsScalarTower.algebraMap_apply k V K]⟩) (fun a b _ _ => add a b)
    (fun a b _ _ ⟨r, e⟩ ⟨s, f⟩ => ⟨r * y b + y a * s + τ * r * s, by simp [e, f]; ring⟩) (top.ge (x := a) trivial)
  rw [← A.stack.O.sum_proj a]
  refine Finset.sum_induction (M := B.A) _ _ add ⟨0, by simp⟩ fun ⟨g, n⟩ d => ?_
  obtain ⟨r, e⟩ := hC g K V τ c l y ne hl hy p (N - n - 1) (by have := le a m _ d; dsimp only at this; omega)
  obtain ⟨f, eq, mem⟩ : ∃ f : B.A, A.stack.O.proj (g, n) a = f ∧ f ∈ A.part (g, n) := ⟨_, rfl, A.stack.O.proj_mem _ a⟩
  obtain ⟨s, h⟩ := near f
  have h := congr(($h).1); have pow : τ.1 ^ N = τ.1 ^ n * τ * τ.1 ^ (N - n - 1) := by rw [← zpow_add_one₀ ne, ← zpow_add₀ ne, ← zpow_natCast]; congr 1; ring
  simp [p _ _ _ mem, q _ _ _ mem, pow, e] at h
  exact ⟨r * s, mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero n ne) (c.val_isUnit g).ne_zero) (by rw [eq]; push_cast; linear_combination h)⟩

theorem valuation_scale {l y : B.A →ₐ[k] V} (hl : B.irr.map l = ⊤) (hy : B.irr.map y = ⊤) {χ : AddChar B.G K} (e : ∀ s : B.Form, l s.val = χ s.deg * y s.val) (g) :
    V.valuation (χ g) = 1 := by
  obtain ⟨⟨x, p⟩, z, q⟩ := And.intro (exists_around hl) (exists_around hy)
  have {g} (gen : B.Generated g) : V.valuation (χ g) = 1 := by
    obtain ⟨⟨a, ma, na⟩, b, mb, nb⟩ := And.intro (gen x) (gen z)
    have u := (V.valuation_eq_one_iff _).1 ((p ⟨_, a, ma⟩).1 na); have v := V.valuation_le_one (l b)
    rw [e, map_mul] at u
    rw [e ⟨_, b, mb⟩, map_mul, (V.valuation_eq_one_iff _).1 ((q ⟨_, b, mb⟩).1 nb), mul_one] at v
    exact v.antisymm (u.ge.trans (mul_le_of_le_one_right' (V.valuation_le_one _)))
  obtain ⟨a, b, -, p, -, q, rfl⟩ := B.exists_ample.choose_spec.exists_sub g
  simp [χ.map_sub_eq_div, this p, this q]

theorem exists_of_map (f : Variety.Map B X) [f.Linear] (fin : ∀ g, ∃ n : ℕ, n ≠ 0 ∧ ∃ d, f.deg d = n • g) (y : B.Coords K) {z : X.A →ₐ[k] V} (top : X.irr.map z = ⊤)
    (e : ∀ a, y.eval (f.ring a) = z a) : ∃ l : B.A →ₐ[k] V, B.irr.map l = ⊤ ∧ ∀ a, l a = y.eval a := by
  obtain ⟨l, χ, hl, eq⟩ := exists_model y V
  have one (g) : V.valuation (χ g) = 1 := by
    obtain ⟨n, ne, d, h⟩ := fin g
    have := valuation_scale (χ := χ.compAddMonoidHom f.deg) (relevant_map f hl) top (fun s => (eq (f.form s)).trans (congrArg _ (e _))) d
    rwa [AddChar.compAddMonoidHom_apply, h, χ.map_nsmul_eq_pow, map_pow, pow_eq_one_iff_left ne] at this
  have val (s : B.Form) : V.valuation (y.eval s.val) = V.valuation (l s.val) := by simp [eq, one]
  have mem (a) : y.eval a ∈ V := form_induction a (fun s => (V.valuation_le_one_iff _).1 (val s ▸ V.valuation_le_one _)) fun a b p q => map_add y.eval a b ▸ add_mem p q
  obtain ⟨x, p⟩ := exists_around hl
  exact ⟨⟨y.eval.toRingHom.codRestrict V mem, fun c => Subtype.ext ((y.eval.commutes c).trans (IsScalarTower.algebraMap_apply k V K c))⟩,
    Around.relevant (x := x) fun s n => (V.valuation_eq_one_iff _).2 ((val s).trans ((V.valuation_eq_one_iff _).1 ((p s).1 n))), fun _ => rfl⟩

@[simps] def action (T : Cone k) : Word.Action ℤ T.B := { part := T.part, graded := T.graded, part_le := T.part_le, irr_homog := T.irr_homog }

def IsRadius (A : Word.Action ℤ B) (N : ℕ) : Prop := ∀ (K : Type) [Field K] [Algebra k K] (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (τ : V) (c)
    (l y l' : B.A →ₐ[k] V), τ.1 ≠ 0 → residue V τ = 0 → B.irr.map l = ⊤ → B.irr.map y = ⊤ → B.irr.map l' = ⊤ → Flows A τ.1 c (l ·) (y ·) → (∀ a, τ ^ N ∣ l' a - l a) →
      ∃ y' : B.A →ₐ[k] V, Flows A τ.1 c (l' ·) (y' ·) ∧ ∀ a, residue V (y' a) = residue V (y a)

open Word
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {w : List C.Node}

theorem scale_comp {A B : Type} [AddCommGroup A] [AddCommGroup B] (γ : ℕ → Fin 2 → A) (e : A →+ B) (χ : AddChar B S) (m) :
    Word.scale γ (χ.compAddMonoidHom e) m = Word.scale (fun j a => e (γ j a)) χ m := funext fun _ => by apply SL2.ext <;> simp [Word.scale]

theorem map_part (F : G.ConeData w k) {g n u} (m : u ∈ ((G.model w k).action F.ξ).part (g, n)) : F.map.ring u ∈ (action F.cone).part (F.map.deg g, F.q * n) := by
  obtain ⟨e, he⟩ : ∃ e : (Fin w.length → ℤ) × ℤ →+ (Fin w.length → ℤ) × ℤ, ∀ d, e d = (F.map.deg d.1, F.q * d.2) :=
    ⟨F.map.deg.prodMap (AddMonoidHom.mulLeft (F.q : ℤ)), fun _ => rfl⟩
  suffices F.pull u.1 ∈ forms k (fun j a => fine w.length F.ξ (F.tower.γ j a)) (e (g, n)) from (he (g, n) ▸ this :)
  intro R _ _ χ a
  have : (χ.compAddMonoidHom (fine _ F.ξ)).compAddMonoidHom F.deg = (χ.compAddMonoidHom e).compAddMonoidHom (fine _ F.ξ) :=
    AddChar.ext _ _ fun d => congrArg χ (.trans (b := (F.map.deg (plain _ _ d), F.q * F.ξ d.2)) (Prod.ext (F.map_deg d).symm ((map_nsmul F.ξ ..).trans (nsmul_eq_mul ..))) (he (fine _ F.ξ d)).symm)
  have := congr(value $(this ▸ F.gal_scale (G.tower w k) (χ.compAddMonoidHom (fine _ F.ξ)) a) u.1)
  rw [scale_comp, scale_comp] at this
  rw [F.value_pull, F.value_pull]; exact this.trans (m R (χ.compAddMonoidHom e) (F.gal a))

theorem coords_ext (F : G.ConeData w k) (u v : F.model.X.Coords K) (h : ∀ a, u.eval (F.map.ring a) = v.eval (F.map.ring a)) (a) : u.eval a = v.eval a := by
  obtain ⟨⟨m, rfl⟩, m', rfl⟩ := And.intro (F.model.coords_surjective u) (F.model.coords_surjective v)
  exact F.model.le a.2 _ m m' (F.same_iff.2 ((G.model w k).same fun f => (F.value_pull m f.1).symm.trans ((h f).trans (F.value_pull m' f.1))))

theorem radius_of_map (A : Word.Action ℤ X) : ∃ N, ∀ (B : Variety k) [B.Projective] (T : Word.Action ℤ B) (f : Variety.Map B X) [f.Linear], ∀ q ≠ 0,
    (∀ {g n u}, u ∈ A.part (g, n) → f.ring u ∈ T.part (f.deg g, (q : ℕ) * n)) → (∀ g, ∃ d, f.deg d = q • g) →
    (∀ (K : Type) [Field K] [Algebra k K] (u v : B.Coords K), (∀ a, u.eval (f.ring a) = v.eval (f.ring a)) → ∀ a, u.eval a = v.eval a) → ∀ M ≥ N, IsRadius T (q * M) := by
  refine (exists_radius A).imp fun N h B _ T f _ d nz part fin inj M le K _ _ V _ _ τ c l y l' ne zero hl hy hl' p near => ?_
  obtain ⟨y', q⟩ : ∃ y' : B.A →ₐ[k] K, Flows T τ.1 c (l' ·) y' := by
    let χ : AddChar (B.G × ℤ) K := ⟨fun d => (τ.1 ^ d.2 * c d.1)⁻¹, by simp, fun _ _ => by simp [zpow_add₀ ne, c.map_add_eq_mul]; ring⟩
    refine ⟨Variety.scale (X := T.stack) ((IsScalarTower.toAlgHom k V K).comp l') χ, fun g n u m => ?_⟩
    rw [← mul_assoc]
    exact ((eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (zpow_ne_zero n ne) (c.val_isUnit g).ne_zero)).1 (Variety.scale_apply (X := T.stack) ((IsScalarTower.toAlgHom k V K).comp l') χ m)).symm
  have close := h K V (τ ^ d) (c.compAddMonoidHom f.deg) (l.comp f.alg) (y.comp f.alg) (l'.comp f.alg) (y'.comp f.alg) (pow_ne_zero _ ne)
    (relevant_map _ hl) (relevant_map _ hy) (fun g n u m => (p _ _ _ (part m)).trans (by rw [zpow_mul, zpow_natCast]; rfl))
    (fun g n u m => (q _ _ _ (part m)).trans (by rw [zpow_mul, zpow_natCast]; rfl)) fun a => (pow_dvd_pow _ le).trans (pow_mul τ _ _ ▸ near _)
  choose r hr using close
  let z : X.A →ₐ[k] V := ⟨(y'.comp f.alg).toRingHom.codRestrict V fun a => Set.mem_of_eq_of_mem (hr a) (y (f.alg a) + τ ^ d * r a).2,
    fun c => Subtype.ext (((y'.comp f.alg).commutes c).trans (IsScalarTower.algebraMap_apply k V K c))⟩
  have res (a) : residue V (z a) = residue V (y (f.alg a)) := by simp [show z a = y (f.alg a) + τ ^ d * r a from Subtype.ext (hr a), zero, nz]
  obtain ⟨x, hx⟩ := exists_around (relevant_map f hy)
  obtain ⟨v, top, e⟩ := exists_of_map (B := B) f (fun g => ⟨d, nz, fin g⟩) (z := z) ⟨y', fun le => (fibre hl' (IsScalarTower.toAlgHom k V K)).relevant <|
      T.stack.le_of_forms (I := T.stack.irr) fun s m => (q _ _ _ s.mem).trans (by simp [show y' s.val = 0 from le m])⟩
    (Around.relevant (x := x) fun s n => (residue_ne_zero_iff_isUnit _).1 (res _ ▸ (residue_ne_zero_iff_isUnit _).2 ((hx s).1 n))) fun _ => rfl
  exact ⟨v, by simpa only [e] using q, inj _ (fibre top (IsScalarTower.toAlgHom k V (ResidueField V))) (fibre hy (IsScalarTower.toAlgHom k V (ResidueField V)))
    fun a => (congrArg (residue V) (Subtype.ext (e _))).trans (res a)⟩

variable (k G w) in
theorem exists_isRadius (ξ) : ∃ N, ∀ F : G.ConeData w k, F.ξ = ξ → ∀ M ≥ N, IsRadius (action F.cone) (F.q * M) :=
  (radius_of_map ((G.model w k).action ξ)).imp fun _ h F e => by
    subst e
    exact @h F.cone.B _ _ F.map (inferInstanceAs F.map.Linear) _ F.q_ne_zero (map_part F)
      (fun g => ⟨fun j => (if j < F.len then 1 else F.q) * g j, funext fun j => show ite _ _ _ * _ = F.q • g j by split_ifs <;> simp [*]⟩) fun _ _ _ => coords_ext F

end ArthurParameters.Limit
