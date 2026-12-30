import Gln.ArtinConjecture.AllFieldsProofs.EveryField.UniformPrimes.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformLevel
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.NewtonLifting
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type} [CommRing R]


theorem MCong.trans' {I : Ideal R} {a b c : Mat n R} (h1 : MatrixCongruent I a b) (h2 : MatrixCongruent I b c) : MatrixCongruent I a c :=
  fun i k => by have := add_mem (h1 i k) (h2 i k); rwa [sub_add_sub_cancel] at this

theorem MCong.symm' {I : Ideal R} {a b : Mat n R} (h : MatrixCongruent I a b) : MatrixCongruent I b a :=
  fun i k => by have := neg_mem (h i k); rwa [neg_sub] at this

theorem MCong.mul_right' {I : Ideal R} {a b : Mat n R} (h : MatrixCongruent I a b) (c : Mat n R) : MatrixCongruent I (a * c) (b * c) :=
  fun i k => by
    have e : (a * c) i k - (b * c) i k = ((a - b) * c) i k := by rw [sub_mul, Matrix.sub_apply]
    rw [e, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (by simpa [Matrix.sub_apply] using h i j)

theorem MCong.mul_left' {I : Ideal R} {a b : Mat n R} (h : MatrixCongruent I a b) (c : Mat n R) : MatrixCongruent I (c * a) (c * b) :=
  fun i k => by
    have e : (c * a) i k - (c * b) i k = (c * (a - b)) i k := by rw [mul_sub, Matrix.sub_apply]
    rw [e, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (by simpa [Matrix.sub_apply] using h j k)

theorem red_smul_congr {I₁ 𝔟 I : Ideal R} (hle : I₁ * 𝔟 ≤ I) {x x' : Mat n R} (h : MatrixCongruent I₁ x x') {l : R}
    (hl : l ∈ 𝔟) : red I (l • x) = red I (l • x') := by
  ext i k
  simp only [red, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Ideal.Quotient.eq, ← mul_sub, mul_comm]
  exact hle (Ideal.mul_mem_mul (h i k) hl)

theorem mult_congr {I₁ 𝔟 J : Ideal R} (hle : I₁ * 𝔟 ≤ J) {x x' : Mat n R} (h : MatrixCongruent I₁ x x') (N : ℕ)
    (m : Mat n (R ⧸ lvl J N)) : Mult 𝔟 (lvl J N) x m ↔ Mult 𝔟 (lvl J N) x' m := by
  constructor <;> rintro ⟨l, hl, s, rfl⟩ <;> refine ⟨l, hl, s, ?_⟩ <;>
    rw [red_smul_congr (I := lvl J N) (hle.trans le_sup_left) h hl]

theorem red_smul (I : Ideal R) (t : R) (B : Mat n R) : red I (t • B) = Ideal.Quotient.mk I t • red I B := by
  ext i k; simp [red, Matrix.map_apply, Matrix.smul_apply, map_mul]

theorem smul_red_one {𝔟 I₁ I : Ideal R} (hle : I₁ * 𝔟 ≤ I) {s : R ⧸ I} (hs : s ∈ 𝔟.map (Ideal.Quotient.mk I))
    {A : Mat n R} (hA : MatrixCongruent I₁ A 1) : s • red I A = s • (1 : Mat n (R ⧸ I)) := by
  obtain ⟨t, ht, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hs
  rw [← red_smul, red_smul_congr hle hA ht, red_smul, red_one]

theorem conj_formula (I : Ideal R) (A B X : Mat n R) (l : R) (s : R ⧸ I) :
    red I A * (red I (l • X) + s • (1 : Mat n (R ⧸ I))) * red I B = red I (l • (A * X * B)) + s • red I (A * B) := by
  rw [mul_add, add_mul]
  congr 1
  · rw [← red_mul, ← red_mul]; congr 1; rw [Matrix.mul_smul, Matrix.smul_mul]
  · rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, ← red_mul]

theorem mult_s_mem {𝔟 I : Ideal R} {m : Mat n (R ⧸ I)} (hm : EntriesInIdealImage₂ 𝔟 m) {l : R} (hl : l ∈ 𝔟) {X : Mat n R}
    {s : R ⧸ I} (e : m = red I (l • X) + s • (1 : Mat n (R ⧸ I))) : s ∈ 𝔟.map (Ideal.Quotient.mk I) := by
  have h0 := hm 0 0
  have h1 : (red I (l • X)) 0 0 ∈ 𝔟.map (Ideal.Quotient.mk I) := by
    simp only [red, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ hl)
  have : s = m 0 0 - (red I (l • X)) 0 0 := by rw [e]; simp
  rw [this]; exact sub_mem h0 h1

section
variable {G : Type} [Group G] {I₁ 𝔟 J : Ideal R} {ρ : G → Mat n R}

theorem IsAdm.matrixCongruent_conj (hρ : IsAdm I₁ 𝔟 J ρ) (g x : G) : MatrixCongruent I₁ (ρ g * ρ x * ρ g⁻¹) (ρ (g * x * g⁻¹)) :=
  MCong.symm' (MCong.trans' (hρ.mul (g * x) g⁻¹) (MCong.mul_right' (hρ.mul g x) _))

theorem IsAdm.matrixCongruent_mul_inv (hρ : IsAdm I₁ 𝔟 J ρ) (g : G) : MatrixCongruent I₁ (ρ g * ρ g⁻¹) 1 :=
  MCong.trans' (MCong.symm' (hρ.mul g g⁻¹)) (by simpa using hρ.one)

theorem mult_conj_adjointAction (hρ : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g x : G) (m : slB n 𝔟 (lvl J N))
    (hm : Mult 𝔟 (lvl J N) (ρ x) (m : Mat n (R ⧸ lvl J N))) :
    Mult 𝔟 (lvl J N) (ρ (g * x * g⁻¹)) ((adB hρ N g m : slB n 𝔟 (lvl J N)) : Mat n (R ⧸ lvl J N)) := by
  obtain ⟨l, hl, s, e⟩ := hm
  have hs := mult_s_mem m.2.1 hl e
  refine ⟨l, hl, s, ?_⟩
  rw [adjointAction_apply₂, e, conj_formula, red_smul_congr (hρ.le_lvl N) (hρ.matrixCongruent_conj g x) hl,
    smul_red_one (hρ.le_lvl N) hs (hρ.matrixCongruent_mul_inv g)]

theorem adjointAction_inv_eq_of_mult (hρ : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (z : G) (m : slB n 𝔟 (lvl J N))
    (hm : Mult 𝔟 (lvl J N) (ρ z) (m : Mat n (R ⧸ lvl J N))) : adB hρ N z⁻¹ m = m := by
  obtain ⟨l, hl, s, e⟩ := hm
  have hs := mult_s_mem m.2.1 hl e
  apply Subtype.ext
  rw [adjointAction_apply₂, inv_inv, e, conj_formula, smul_red_one (hρ.le_lvl N) hs (hρ.inv_mul z)]
  have H : MatrixCongruent I₁ (ρ z⁻¹ * ρ z * ρ z) (ρ z) := by simpa using MCong.mul_right' (hρ.inv_mul z) (ρ z)
  rw [red_smul_congr (hρ.le_lvl N) H hl]

theorem adjointAction_inv_apply_apply (hρ : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g : G) (m : slB n 𝔟 (lvl J N)) :
    adB hρ N g⁻¹ (adB hρ N g m) = m := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem adjointAction_apply_inv_apply (hρ : IsAdm I₁ 𝔟 J ρ) (N : ℕ) (g : G) (m : slB n 𝔟 (lvl J N)) :
    adB hρ N g (adB hρ N g⁻¹ m) = m := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
end

theorem good_conj {D : Setting p} {I₁ 𝔟 J : Ideal R} {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) {N a : ℕ}
    {ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))}
    (hd : Dual.IsDual (adB hρ N) ρ' AddMonoidHom.eval) {y : D.K.G → (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))}
    (hy : y ∈ DiscreteCohomology.Z1 ρ' ⊤) (h x : D.K.G) (hx : eps p x = 1) :
    Good 𝔟 J N a ρ y (h * x * h⁻¹) ↔ Good 𝔟 J N a ρ y x := by
  have hcoc : ∀ u v : D.K.G, y (u * v) = y u + ρ' u (y v) := fun u v => hy.2 u v (Subgroup.mem_top _) (Subgroup.mem_top _)
  have htors := hd.toIsPairing.tors
  have F2 : ∀ (g : D.K.G) (f : slB n 𝔟 (lvl J N) →+ ZMod (p ^ a)) (m : slB n 𝔟 (lvl J N)),
      ρ' g f m = pmul ((eps p (g : 𝔾 p) : ℤ_[p])) (f (adB hρ N g⁻¹ m)) := by
    intro g f m
    have := hd.toIsPairing.equiv g (adB hρ N g⁻¹ m) f
    rw [adjointAction_apply_inv_apply] at this
    exact this
  set z := h * x * h⁻¹ with hz
  have hepsz : eps p (z : 𝔾 p) = 1 := by
    simp only [hz, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hx, mul_one, mul_inv_cancel]
  have hy1 : y 1 = 0 := DiscreteCohomology.Z1.map_one hy
  have hinv : ρ' h (y h⁻¹) = - y h := by
    have := hcoc h h⁻¹; rw [mul_inv_cancel, hy1] at this; exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hz1 : h * x = z * h := by rw [hz]; group
  have F3 : y z = y h + ρ' h (y x) - ρ' z (y h) := by
    have e1 : y z = y (h * x) + ρ' (h * x) (y h⁻¹) := by rw [hz]; exact hcoc (h * x) h⁻¹
    rw [e1, hcoc h x, hz1, map_mul, Module.End.mul_apply, hinv, map_neg]
    abel
  have F5 : ∀ m : slB n 𝔟 (lvl J N), Mult 𝔟 (lvl J N) (ρ z) (m : Mat n (R ⧸ lvl J N)) →
      y z m = pmul ((eps p (h : 𝔾 p) : ℤ_[p])) (y x (adB hρ N h⁻¹ m)) := by
    intro m hm
    rw [F3, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, F2 z, hepsz, Units.val_one, pmul_one htors,
      adjointAction_inv_eq_of_mult hρ N z m hm, F2 h]
    abel
  constructor
  · intro H m' hm'
    have hm2 := mult_conj_adjointAction hρ N h x m' hm'
    have := H _ hm2
    rw [F5 _ hm2, adjointAction_inv_apply_apply] at this
    have e := congrArg (pmul (((eps p (h : 𝔾 p))⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) this
    rwa [← pmul_mul htors, Units.inv_mul, pmul_one htors, map_zero] at e
  · intro H m hm
    rw [F5 m hm]
    have hx' : x = h⁻¹ * z * h⁻¹⁻¹ := by rw [hz]; group
    have := H (adB hρ N h⁻¹ m) (by rw [hx']; exact mult_conj_adjointAction hρ N h⁻¹ z m hm)
    rw [this, map_zero]

theorem good_mul_inertia {D : Setting p} {I₁ 𝔟 J : Ideal R} {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) {N a : ℕ}
    {ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))} {Sset : Set (Place p)}
    {y : D.K.G → (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))} (hy : y ∈ Dual.Z1S ρ' Sset) {w : Place p} (hw : w ∉ Sset)
    (x i : D.K.G) (hi : (i : 𝔾 p) ∈ w.I) (hρi : MatrixCongruent I₁ (ρ i) 1) :
    Good 𝔟 J N a ρ y (x * i) ↔ Good 𝔟 J N a ρ y x := by
  have hyi : y i = 0 := hy.2 w hw i hi
  have hcoc : y (x * i) = y x + ρ' x (y i) := hy.1.2 x i (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hmc : MatrixCongruent I₁ (ρ (x * i)) (ρ x) := MCong.trans' (hρ.mul x i) (by simpa using MCong.mul_left' hρi (ρ x))
  rw [hyi, map_zero, add_zero] at hcoc
  simp only [Good, hcoc]
  exact forall_congr' fun m => imp_congr_left (mult_congr hρ.le hmc N _)

theorem mult_congr' {I' 𝔟 I : Ideal R} (hle : I' * 𝔟 ≤ I) {x x' : Mat n R} (h : MatrixCongruent I' x x')
    (m : Mat n (R ⧸ I)) : Mult 𝔟 I x m ↔ Mult 𝔟 I x' m := by
  constructor <;> rintro ⟨l, hl, s, rfl⟩ <;> refine ⟨l, hl, s, ?_⟩ <;> rw [red_smul_congr hle h hl]

theorem MCong.mono' {I I' : Ideal R} (hII : I ≤ I') {a b : Mat n R} (h : MatrixCongruent I a b) : MatrixCongruent I' a b :=
  fun i k => hII (h i k)

theorem of_mem_smul_top {I : Ideal R} {x y : Mat n R} (h : x - y ∈ I • (⊤ : Submodule R (Mat n R))) :
    MatrixCongruent I x y := fun i k => by
  let f : Mat n R →ₗ[R] R :=
    { toFun := fun z => z i k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have := IsCont.map_mem_smul f (N := ⊤) (P := ⊤) (fun _ _ => trivial) h
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at this
  exact this

theorem good_locConst {D : Setting p} {I₁ 𝔟 J : Ideal R} {ρ : D.K.G → Mat n R} (hρ : IsAdm I₁ 𝔟 J ρ) (cont : IsCont R ρ)
    {N a : ℕ} {ρ' : Representation ℤ D.K.G (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))}
    {y : D.K.G → (slB n 𝔟 (lvl J N) →+ ZMod (p ^ a))} (hy : y ∈ DiscreteCohomology.Z1 ρ' ⊤) :
    ∃ M : LimitField p, ∀ g u : D.K.G, (u : 𝔾 p) ∈ M → (Good 𝔟 J N a ρ y (g * u) ↔ Good 𝔟 J N a ρ y g) := by
  obtain ⟨U, hU⟩ := hy.1
  obtain ⟨V, hV⟩ := Aux.AuxiliaryPrimeExistence₃.exists_open (cont.eventually_mem_top N (1 : D.K.G))
  refine ⟨V.toOpenSubgroup ⊓ U.toOpenSubgroup, fun g u hu => ?_⟩
  have hu' : (u : 𝔾 p) ∈ V ∧ (u : 𝔾 p) ∈ U := hu
  have hyu : y (g * u) = y g := hU g u (Subgroup.mem_top _) (Subgroup.mem_top _) hu'.2
  have h2 : MatrixCongruent (Ring.jacobson R ^ N) (ρ u) (ρ 1) := of_mem_smul_top (hV u hu'.1)
  have h3 : MatrixCongruent I₁ (ρ g * ρ 1) (ρ g) := MCong.symm' (by simpa using hρ.mul g 1)
  have hM : MatrixCongruent (I₁ ⊔ Ring.jacobson R ^ N) (ρ (g * u)) (ρ g) :=
    MCong.trans' (MCong.mono' le_sup_left (hρ.mul g u))
      (MCong.trans' (MCong.mono' le_sup_right (MCong.mul_left' h2 (ρ g))) (MCong.mono' le_sup_left h3))
  have hle : (I₁ ⊔ Ring.jacobson R ^ N) * 𝔟 ≤ lvl J N := by
    rw [Ideal.sup_mul]; exact sup_le_sup hρ.le (Ideal.mul_le.2 fun r hr s _ => Ideal.mul_mem_right _ _ hr)
  simp only [Good, hyu]
  exact forall_congr' fun m => imp_congr_left (mult_congr' hle hM _)

end ArtinAllFieldsProofs.UniformLevel
