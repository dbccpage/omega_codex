import Gln.GaussianModel.ArthurParameters.BaseChange.Comparison

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Steinberg
open NumberField Matrix MeasureTheory Filter Topology Chevalley Module
open GaussianFoundations.Ideles (Place)
open KatoIdentity (step mean)
open scoped AdeleRing Pointwise InnerProductSpace
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {E F H Γ : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Group Γ] {v u : Place E} {φ : ℕ → H} {A B : H →L[ℂ] H} {r : ℝ}

theorem acts_of_le (one : ∀ k, ‖φ k‖ = r) (le : star A * A ≤ B) (h : Acts φ B 0) : Acts φ A 0 := by
  simp only [Acts, zero_smul, sub_zero] at h ⊢
  refine squeeze_zero_norm (fun k => Real.le_sqrt_of_sq_le ?_) (by simpa using (h.norm.mul_const r).sqrt : Tendsto (fun k => √(‖B (φ k)‖ * r)) _ _)
  have := le.re_inner_nonneg_left (φ k)
  rw [_root_.sub_apply, inner_sub_left, map_sub, sub_nonneg] at this
  exact (A.apply_norm_sq_eq_inner_adjoint_left _).trans_le (this.trans (one k ▸ re_inner_le_norm _ _))

theorem acts_of_mul (one : ∀ k, ‖φ k‖ = r) (a : A ≤ 1) (p : 0 ≤ B) (b : B ≤ 1) (c : Commute A B) (h : Acts φ (A * B) 1) : Acts φ B 1 := by
  have := add_nonneg (((Commute.one_left B).sub_left c).mul_nonneg (sub_nonneg.2 a) p) (((Commute.one_left B).sub_left (.refl B)).mul_nonneg (sub_nonneg.2 b) p)
  rw [← sub_sub_cancel 1 B, ← sub_zero (1 : ℂ)]
  exact Acts.one.sub (acts_of_le (A := 1 - B) (B := 1 - A * B) one (sub_nonneg.1 (this.trans_eq (by rw [star_sub, star_one, p.star_eq]; noncomm_ring)))
    (by simpa using Acts.one.sub h))

theorem star_coset (π : Γ →* H ≃ₗᵢ[ℂ] H) (I x) : star (coset π I x) = coset π I x⁻¹ := by simp [coset, star_proj, star_op, mul_assoc]

theorem exists_word {J : Type} (s : Finset J) (x : J → Γ) (z : J → ℂ) : ∃ t : FreeAlgebra ℂ Γ, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : Γ → H →L[ℂ] H), (∀ y, ‖c y‖ ≤ 1) → (∀ y, c y⁻¹ = star (c y)) → 0 ≤ FreeAlgebra.lift ℂ c t ∧ FreeAlgebra.lift ℂ c t ≤ 1 ∧
      ∀ φ : ℕ → H, (∀ k, ‖φ k‖ = 1) → (Acts φ (FreeAlgebra.lift ℂ c t) 1 ↔ ∀ j ∈ s, Acts φ (c (x j)) (z j)) := by
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt one_pos (∑ j ∈ s, (1 + ‖z j‖) ^ 2)
  refine ⟨1 - (ε : ℂ) • ∑ j ∈ s, (.ι ℂ (x j)⁻¹ - star (z j) • 1) * (.ι ℂ (x j) - z j • 1), fun {H} _ _ _ c le adj => ?_⟩
  obtain ⟨g, e⟩ : ∃ g : J → H →L[ℂ] H, ∀ j, g j = c (x j) - z j • 1 := ⟨_, fun _ => rfl⟩
  rw [show FreeAlgebra.lift ℂ c _ = 1 - ε • ∑ j ∈ s, star (g j) * g j by simp [e, adj, ← Complex.coe_smul ε, -Complex.coe_smul]]
  have p : 0 ≤ ε • ∑ j ∈ s, star (g j) * g j := smul_nonneg pos.le (Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _)
  refine ⟨sub_nonneg.2 ((CStarAlgebra.norm_le_one_iff_of_nonneg _ p).1 (le_trans ?_ lt.le)), sub_le_self _ p, fun φ one => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg pos.le, mul_comm]
    refine mul_le_mul_of_nonneg_right (norm_sum_le_of_le _ fun j _ => ?_) pos.le
    rw [CStarRing.norm_star_mul_self, ← sq, e]
    gcongr
    exact norm_sub_le_of_le (le _) ((norm_smul ..).trans_le (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le))
  have iff (j) : Acts φ (c (x j)) (z j) ↔ Acts φ (g j) 0 := by simp [Acts, e]
  simp only [iff, ← Complex.coe_smul ε]
  refine ⟨fun h j m => acts_of_le one (Finset.single_le_sum (f := fun j => star (g j) * g j) (fun _ _ => star_mul_self_nonneg _) m) ?_, fun h => ?_⟩
  · simpa [-Complex.coe_smul, pos.ne'] using (Acts.one.sub h).smul (ε : ℂ)⁻¹
  simpa using Acts.one.sub (Acts.smul (Finset.sum_induction (fun j => star (g j) * g j) (Acts φ · 0) (fun _ _ p q => by simpa using p.add q) .zero
    fun j m => by simpa [Acts, Function.comp_def] using ((star (g j)).continuous.tendsto 0).comp (h j m)) ε)

variable (C) in
theorem exists_finset_acts_char_iff : ∃ s : Finset (ι → ℤ), ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : (ι → ℤ) → H →L[ℂ] H}, Multiplies (contracting C) U →
    ∀ φ (η : ι → ℂˣ), (∀ μ ∈ s, Acts φ (U μ) (char μ η)) ↔ ∀ μ, Contracts C μ → Acts φ (U μ) (char μ η) := by
  obtain ⟨Λ, ⟨μ, fol⟩, h⟩ := exists_cone (C := C) (a := 0) (by simp [pair_apply]) ∅
  have p : Contracts C μ := by simpa using (h _ (fol 0 le_rfl 0 (by simp))).1
  have q (i) : Contracts C (μ + Pi.single i 1) := (h _ (fol 0 le_rfl _ (by simp [Pi.single_apply, apply_ite (|·| ≤ (1 : ℝ))]))).1
  refine ⟨insert μ (Finset.univ.image (μ + Pi.single · 1)), fun {H} _ _ U mul φ η => ⟨fun h ν d => ?_, fun h => by simp [h, p, q]⟩⟩
  let P (μ) := Contracts C μ ∧ Acts φ (U μ) (char μ η)
  have add {a b} (p : P a) (q : P b) : P (a + b) := ⟨(contracting C).add_mem p.1 q.1, by simpa [mul _ p.1 _ q.1, char_add] using p.2.mul q.2⟩
  have base : P μ := ⟨p, h _ (by simp)⟩
  let S : AddSubgroup (ι → ℤ) :=
    { carrier := {ν | ∃ a, P a ∧ P (a + ν)}
      zero_mem' := ⟨μ, base, by rwa [add_zero]⟩
      add_mem' := fun ⟨a, p, q⟩ ⟨b, r, s⟩ => ⟨_, add p r, add_add_add_comm a _ b _ ▸ add q s⟩
      neg_mem' := fun ⟨a, p, q⟩ => ⟨_, q, by rwa [add_neg_cancel_right]⟩ }
  obtain ⟨a, p, q⟩ := S.pi_mem_of_single_mem ν fun i => by simpa [← Pi.single_smul, -zsmul_eq_mul] using S.zsmul_mem (x := Pi.single i 1) ⟨μ, base, q i, h _ (by simp)⟩ (ν i)
  have := (Tendsto.sub q.2 (((U ν).continuous.tendsto 0).comp p.2)).const_smul (char a η).1⁻¹
  rw [add_comm, mul _ d _ p.1, add_comm] at this
  simpa [Acts, smul_sub, char_add, mul_smul] using this

structure Focus (ℓ : Tame u) (π : G.points (u.adicCompletion E) →* H ≃ₗᵢ[ℂ] H) (η : ι → ℂˣ) (T : H →L[ℂ] H) : Prop where
  nonneg : 0 ≤ T
  le_one : T ≤ 1
  commute {B : H →L[ℂ] H} : (∀ g, Commute B (coset π (iwahori G ℓ) g)) → Commute B T
  acts {φ : ℕ → H} : (∀ k, ‖φ k‖ = 1) → (Acts φ T 1 ↔ IsEigen G ℓ π η φ)

def modulus (ℓ : Tame u) (_ : ι) : ℂˣ := .mk0 _ (pow_ne_zero ℓ.d (Nat.cast_ne_zero.2 (Spectrum.absNorm_ne_zero u)))

theorem exists_focus (x : (ι → ℤ) → Γ) (η : ι → ℂˣ) : ∃ t : FreeAlgebra ℂ Γ, ∀ {E H : Type} [Field E] [NumberField E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {u : Place E} (ℓ : Tame u) (π : _ →* H ≃ₗᵢ[ℂ] H) (β : Γ →* _), (∀ μ, β (x μ) = step G ℓ μ) →
      Focus G ℓ π (modulus ℓ * η) (FreeAlgebra.lift ℂ (fun y => coset π (iwahori G ℓ) (β y)) t) := by
  obtain ⟨s, few⟩ := exists_finset_acts_char_iff C
  refine (exists_word s x (char · η)).imp fun t h E H _ _ _ _ _ u ℓ π β e => ?_
  obtain ⟨p, q, r⟩ := h (fun y => coset π (iwahori G ℓ) (β y)) (fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [norm_coset_le])) (by simp [star_coset])
  refine ⟨p, q, fun c => ?_, fun {φ} one => (r φ one).trans (.trans (forall₂_congr fun μ _ => ?_) ((few (multiplies_shift G ℓ π) φ _).trans ⟨.mk one, (·.2)⟩))⟩
  · clear h p q r
    induction t <;> simp_all [Algebra.commute_algebraMap_right]
  have : shift G ℓ π μ = (char μ (modulus ℓ)).1 • coset π (iwahori G ℓ) (step G ℓ μ) := congrArg (· • _) (by
    simp only [char, MonoidHom.mk'_apply, Units.coe_prod, Units.val_zpow_eq_zpow_val, modulus, Units.val_mk0]
    exact Finset.univ.induction (by simp) (by simp +contextual [zpow_add₀ (pow_ne_zero ℓ.d (Nat.cast_ne_zero (R := ℂ) |>.2 (Spectrum.absNorm_ne_zero u)))]))
  rw [this, e, map_mul]
  exact ⟨(·.smul _), fun h => by simpa using h.smul (char μ (modulus ℓ)).1⁻¹⟩

variable (u) in
def bare : Tame u := { Tame.whole u with S := ⊥, unit := by simp }

theorem iwahori_eq {ℓ : Tame u} (e : ℓ.S = ⊥) : iwahori G ℓ = radical G u := by simp [iwahori, e, Subgroup.pi_bot]

variable {G} {R : Type} [Group R] [TopologicalSpace R] {S : Level (G.points 𝔸[E]) R}

theorem coset_mul_coset (h : Tamed G u S) {ℓ : Tame u} (e : ℓ.S = ⊥) (π : _ →* H ≃ₗᵢ[ℂ] H) {β : Γ →* _} (onto : Function.Surjective β) (I : Subgroup Γ) [KatoIdentity.Finitary (Γ ⧸ I) I]
    (mem : ∀ g, β g ∈ iwahori G ℓ ↔ g ∈ I) (a) (y : Γ) :
    coset π S.K a * coset (π.comp (G.place u)) (iwahori G ℓ) (β y) = mean I (y : Γ ⧸ I) fun p => coset π S.K (a * G.place u (β p.out)) := by
  ext x
  have same : fixed (π.comp (G.place u)) (iwahori G ℓ) = fixed ((π.comp (G.place u)).comp β) I := Submodule.ext fun _ => onto.forall.trans (forall_congr' fun g => imp_congr_left (mem g))
  have fix : proj π S.K x ∈ fixed (π.comp (G.place u)) (iwahori G ℓ) := fun _ m => proj_mem π _ x _ (h.place_mem (iwahori_eq G e ▸ m))
  have := KatoIdentity.proj_eq_avg (L := I) (same.le fix) y
  simp only [proj, ← same] at this
  refine .trans ?_ (KatoIdentity.map_mean (ContinuousLinearMap.apply ℂ H x).1).symm
  simp only [coset.eq_1 π, map_mul (op π)]
  refine .trans ?_ ((congrArg (proj π S.K * op π a) (this.trans (KatoIdentity.avg_apply _))).trans (KatoIdentity.map_mean (proj π S.K * op π a).1))
  refine congrArg (proj π S.K * op π a) ((DFunLike.congr_fun (h.commute_level ℓ π (β y)).eq x).trans ?_)
  rw [mul_apply_eq_comp, coset_apply, proj_eq_self.2 fix]; rfl

variable [IsTopologicalGroup R] [T2Space R] [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R] [SecondCountableTopology R] {ρ : Measure R} [ρ.IsHaarMeasure]
  [ρ.IsMulRightInvariant] {χ η : ι → ℂˣ} {ℓ : Tame v} {ℓ' : Tame u}

theorem Focus.isolated {T ψ} (f : Focus G ℓ' (KatoIdentity.localRep G u) η T) (h : Tamed G v S) (h' : Tamed G u S) (ne : v ≠ u) (d : Damps ρ ψ) (tight : ¬Escapes G ℓ χ) :
    Commute (S.smooth ρ (automorphic G E) ψ) T ∧ Isolated G ℓ (KatoIdentity.localRep G v) χ (T * S.smooth ρ (automorphic G E) ψ) ∧
      ∀ {φ : ℕ → _} {r}, (∀ k, ‖φ k‖ = r) → Acts φ (T * S.smooth ρ (automorphic G E) ψ) 1 → Acts φ (S.smooth ρ (automorphic G E) ψ) 1 ∧ Acts φ T 1 := by
  have iso := h.isolated d (fun φ a b c => tight ⟨φ, a, b, c⟩) (exists_thin G ℓ)
  have c : Commute (S.smooth ρ (automorphic G E) ψ) T := f.commute fun g =>
    (commute_coset (π := KatoIdentity.localRep G u) (fun g => S.commute_op ρ (automorphic G E) ψ (h'.real g)) _ g).symm.mul_left (h'.commute_level ℓ' _ g)
  generalize S.smooth ρ (automorphic G E) ψ = A at iso c
  have p : 0 ≤ A := (A.nonneg_iff_isPositive).2 iso.positive
  have q := (CStarAlgebra.norm_le_one_iff_of_nonneg _ p).1 iso.norm
  have key {φ : ℕ → _} {r} (one : ∀ k, ‖φ k‖ = r) (a : Acts φ (T * A) 1) :=
    And.intro (acts_of_mul one f.le_one p q c.symm a) (acts_of_mul one q f.nonneg f.le_one c (c.eq ▸ a))
  exact ⟨c, ⟨ContinuousLinearMap.nonneg_iff_isPositive.1 (c.symm.mul_nonneg f.nonneg p),
    (norm_mul_le_of_le ((CStarAlgebra.norm_le_one_iff_of_nonneg _ f.nonneg).2 f.le_one) iso.norm).trans (one_mul _).le,
    fun g => .mul_left (f.commute fun y => commute_coset (π := KatoIdentity.localRep G v) (fun x => (commute_coset (π := KatoIdentity.localRep G u)
      (fun y => (G.commute_place v (Norms.component_place_ne G u ne y) x).map (op (automorphic G E))) _ y).symm) _ g).symm (iso.commute g),
    fun φ e a => iso.tight φ e (key e.1 a).1, iso.thin.imp fun _ t => ⟨t.1, fun χ φ e a => t.2 χ φ e (key e.1 a).1⟩⟩, key⟩

end ArthurParameters.Change.Steinberg
