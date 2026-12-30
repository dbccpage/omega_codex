import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.GluingAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ProductRules
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces.FaceGluing
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Purity₃ Function CancellationLemmas₂
open Pat (OO)
open MC (𝔸 co measureRingMap)
open LocalAtP (meas)
variable {p : ℕ} [Fact p.Prime] {A B Q R G V k ι : Type} [CommRing A] [CommRing B] [CommRing Q] [CommRing R]

theorem descend {g : A →+* Q} (su : Surjective g) {y : A →+* B} (l : RingHom.ker g ≤ RingHom.ker y) : ∃ π : Q →+* B, π.comp g = y :=
  ⟨_, g.liftOfSurjective_comp su ⟨y, l⟩⟩

variable [IsCNL B] [IsCNL Q] [CommGroup G] [TopologicalSpace G] [AddCommGroup V] [Field k] [Module k V] [Fintype ι]

theorem on_letters [IsFiniteZpModule p G] [Module Q V] {N} (hN : N ∈ [⊥, CommGroup.torsion G]) (μ : ι → 𝔸 Q G) (x : ι → V) :
    ∃ (τ : Type) (_ : Fintype τ) (U : τ → OpenSubgroup G) (a : τ → G) (j : τ → ℤ) (ν : τ → 𝔸 Q G), (∀ i, N ≤ (U i).toSubgroup) ∧
      ∀ U', N ≤ U'.toSubgroup → ∀ a' j', comb μ x U' a' j' = comb ν (fun i => comb μ x (U i) (a i) (j i)) U' a' j' := by
  obtain ⟨s, le, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (coefs_fg (N := N) μ x)
  choose U a j l e using fun y : s => le y.2
  obtain ⟨ν, h⟩ := CancellationLemmas₂.lift (p := p) (μ := μ) (x := x) (v := fun i => comb μ x (U i) (a i) (j i)) hN (eq.le.trans (Submodule.span_mono fun y m => ⟨⟨y, m⟩, e _⟩))
  exact ⟨s, inferInstance, U, a, j, ν, l, h⟩

theorem divides [IsFiniteZpModule p G] {j : B →+* R} {t : R} (un : IsUnit t) {μ μ' : 𝔸 B G} (w Θ : 𝔸 B G) (ν : ι → 𝔸 B G) (r : ι → R)
    (e : ∀ U a k, t * j (co μ' U a k) = ∑ i, j (co (w * Θ * ν i) U a k) * r i)
    (h : (∃ K, ∀ U a k, ∑ i, j (co (ν i) U a k) * r i = K * j (co μ U a k)) ∨ ∀ U a k, co μ U a k = co Θ U a k) : Divides j μ μ' := by
  refine (Submodule.smul_mem_iff_of_isUnit _ un).1 ?_
  obtain ⟨K, h⟩ | h := h
  · obtain ⟨_, sm⟩ : ∃ _ : Module B R, ∀ (b : B) (r : R), b • r = j b * r := ⟨.compHom R j, fun _ _ => rfl⟩
    rw [show t • j ∘ meas μ' = K • j ∘ meas (μ * (w * Θ)) from funext fun ⟨U, a, k⟩ => by
      simpa [comb, sm, meas, e, mul_comm K, mul_comm μ] using comb_mul (p := p) (U := U) (μ := ν) (x := r) (μ' := fun _ : Unit => μ) (v := fun _ => K)
        (by simp [comb, sm, h, mul_comm K]) (w * Θ) a k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have c (f U a k) : co (μ * f) U a k = co (f * Θ) U a k := by
      simpa [comb, mul_comm μ] using comb_mul (p := p) (U := U) (μ := fun _ : Unit => μ) (x := fun _ => (1 : B)) (μ' := fun _ : Unit => Θ) (v := fun _ => 1)
        (by simp [comb, h]) f a k
    rw [show t • j ∘ meas μ' = ∑ i, r i • j ∘ meas (μ * (w * ν i)) from funext fun _ => by simp [meas, e, c, mul_comm (r _), mul_right_comm w Θ]]
    exact sum_mem fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {n : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔷 : ZetaOperatorFamily 𝔱} {κ : 𝔷.Kind}

def inc (l : (𝔷.zetaAlphabet true S).L) : (𝔷.zetaAlphabet false S).L := ⟨l.1, l.2.le, fun _ => l.2.reg rfl, l.2.letter⟩

variable (κ) in
def Mult [Module Q V] {r} (t : Q) (F : 𝔸 Q T.LevelClassGroup) (ρ₁ ρ : (𝔷.zetaAlphabet r S).L → V) : Prop := ∃ (ι : Type) (_ : Fintype ι) (μ : ι → 𝔸 Q T.LevelClassGroup) (x : ι → V),
  (∀ U a j ok, ρ₁ ⟨(κ, ⟨T, U, a, j⟩), ok⟩ = comb μ x U a j) ∧ ∀ U a j ok, t • ρ ⟨(κ, ⟨T, U, a, j⟩), ok⟩ = comb (fun i => F * μ i) x U a j

section
variable [Module Q V] {φ : Q →+* k} (dp : S.IsDeep) (le : 𝔷.X κ ⊔ S ≤ T) (sm : ∀ (b : Q) (v : V), φ b • v = b • v)
include dp le

theorem admissible_letter_of_regular {N} (hN : N ∈ [⊥, CommGroup.torsion T.LevelClassGroup]) (h : 𝔷.Reg S κ T N) {U : OpenSubgroup T.LevelClassGroup} (l : N ≤ U.toSubgroup) (a j) : 𝔷.Ok true S (κ, ⟨T, U, a, j⟩) :=
  ⟨le, fun _ => ⟨N, hN, l, h⟩, fun _ => ZetaOperatorFamily.isLetter dp (by exact le)⟩

include sm
theorem exists_mult [Module.Finite k V] (inj : Injective φ) {ρ₁ ρ : (𝔷.zetaAlphabet false S).L → V} {v : (𝔷.zetaAlphabet false S).L → k} {w : 𝔸 Q T.LevelClassGroup}
    (H : ∀ f : V →ₗ[k] k, TimesAt κ φ (f ∘ ρ₁) v (f ∘ ρ) w) {t : Q} (nt : t ≠ 0) (θ : 𝔷.Kind × MC.ThetaCoefficientIndex D.K → Q) (th : ∀ l, φ t * v l = φ (θ l.1)) :
    ∃ Θ : 𝔸 Q T.LevelClassGroup, (∀ U a j, co Θ U a j = θ (κ, ⟨T, U, a, j⟩)) ∧ Mult κ t (w * Θ) (ρ₁ ∘ inc) (ρ ∘ inc) := by
  have ok (U a j) : 𝔷.Ok false S (κ, ⟨T, U, a, j⟩) := ⟨le, fun h => Bool.noConfusion h, fun _ => ZetaOperatorFamily.isLetter dp (by exact le)⟩
  replace nt := (map_ne_zero_iff φ inj).2 nt
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : 𝔸 Q T.LevelClassGroup, ∀ U a j, co Θ U a j = θ (κ, ⟨T, U, a, j⟩) := by
    obtain ⟨_, sm⟩ : ∃ _ : Module Q k, ∀ (b : Q) (r : k), b • r = r * φ b := ⟨.compHom k φ, fun _ _ => mul_comm ..⟩
    obtain ⟨m, -, x, -, μ, -, h, -⟩ := H 0
    have e (U a j) : comb μ (fun i => φ t * x i) U a j = θ (κ, ⟨T, U, a, j⟩) • 1 := by
      rw [sm, ← th ⟨_, ok U a j⟩, h]; simp only [comb, sm, one_mul, Finset.mul_sum, mul_assoc]
    obtain ⟨ν, h⟩ := CancellationLemmas₂.lift (p := p) (N := ⊥) (μ := μ) (x := fun i => φ t * x i) (v := fun _ : Unit => 1) (by simp)
      (coefs_le fun _ _ _ _ => by rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩))
    exact ⟨ν (), fun U a j => inj (by simpa [comb, sm] using (h U bot_le a j).symm.trans (e U a j))⟩
  obtain ⟨ι, _, μ, x, e⟩ : ∃ (ι : Type) (_ : Fintype ι) (μ : ι → 𝔸 Q T.LevelClassGroup) (x : ι → V), ∀ U a j, ρ₁ ⟨_, ok U a j⟩ = comb μ x U a j := by
    have b := Module.finBasis k V
    choose m x _ μ _ h _ using fun i => H (b.coord i)
    refine ⟨Σ i, Fin (m i), inferInstance, fun i => μ i.1 i.2, fun i => x i.1 i.2 • b i.1, fun U a j => (b.sum_repr _).symm.trans ?_⟩
    simp only [comb, Fintype.sum_sigma, ← sm, smul_smul, ← Finset.sum_smul, mul_comm (φ _)]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • b i) (h i U a j _)
  refine ⟨Θ, hΘ, ι, inferInstance, μ, x, fun U a j _ => e U a j, fun U a j _ => Module.eval_apply_injective k (LinearMap.ext fun f => ?_)⟩
  have := (H f).isMeas dp (x := fun i => f (x i)) (μ := μ) (x' := fun _ : Unit => (φ t)⁻¹) (μ' := fun _ => Θ)
    (fun U a j _ => by rw [comp_apply, e]; simp [comb, ← sm, mul_comm (φ _)])
    (fun U a j ok => by rw [Fintype.sum_unique, hΘ, ← th ⟨_, ok⟩, inv_mul_cancel_left₀ nt]) U a j (ok U a j)
  simp only [comp_apply, Fintype.sum_prod_type, Fintype.sum_unique] at this
  simp only [Module.Dual.eval_apply]
  simp only [comb, ← sm, map_sum, map_smul, comp_apply, inc, this, smul_eq_mul, Finset.mul_sum, mul_right_comm w Θ]
  exact Finset.sum_congr rfl fun i _ => by field_simp

variable {g : A →+* Q} (su : Surjective g) {t : A} {w Θ F : 𝔸 Q T.LevelClassGroup} {ρ₁ ρ : (𝔷.zetaAlphabet true S).L → V}
include su

theorem Mult.letters (h : Mult κ (g t) F ρ₁ ρ) {N} (hN : N ∈ [⊥, CommGroup.torsion T.LevelClassGroup]) (reg : 𝔷.Reg S κ T N) :
    ∃ (τ : Type) (_ : Fintype τ) (l : τ → (𝔷.zetaAlphabet true S).L) (ν : τ → 𝔸 Q T.LevelClassGroup), ∀ U a j ok, N ≤ U.toSubgroup →
      ρ₁ ⟨(κ, ⟨T, U, a, j⟩), ok⟩ = ∑ i, φ.comp g (surjInv su (co (ν i) U a j)) • ρ₁ (l i) ∧
      φ.comp g t • ρ ⟨(κ, ⟨T, U, a, j⟩), ok⟩ = ∑ i, φ.comp g (surjInv su (co (F * ν i) U a j)) • ρ₁ (l i) := by
  obtain ⟨ι, _, μ, x, e₁, e⟩ := h
  obtain ⟨τ, _, U, a, j, ν, l, h⟩ := on_letters (p := p) hN μ x
  refine ⟨τ, ‹_›, fun i => ⟨_, admissible_letter_of_regular dp le hN reg (l i) (a i) (j i)⟩, ν, fun U a j ok l => ?_⟩
  simp only [RingHom.comp_apply, surjInv_eq su, sm, e₁, e]
  exact ⟨h U l a j, comb_mul (p := p) (h U l) F a j⟩

theorem Mult.both (h : Mult κ (g t) F ρ₁ ρ) {𝔮 : Ideal Q} [𝔮.IsPrime] (nt : g t ∉ 𝔮) (nd : ∀ N ∈ [⊥, CommGroup.torsion T.LevelClassGroup], 𝔷.Reg S κ T N → NoDiv N 𝔮 F) {U a j}
    (ok : 𝔷.Ok true S (κ, ⟨T, U, a, j⟩)) : Over (φ.comp g) (𝔮.comap g) ρ₁ (ρ ⟨_, ok⟩) ∧ Over (φ.comp g) (𝔮.comap g) ρ (ρ₁ ⟨_, ok⟩) := by
  obtain ⟨N, hN, l, reg⟩ : ∃ N ∈ [⊥, CommGroup.torsion T.LevelClassGroup], N ≤ U.toSubgroup ∧ 𝔷.Reg S κ T N := ok.reg rfl
  obtain ⟨τ, _, ls, ν, e⟩ := h.letters dp le sm su hN reg
  refine ⟨⟨t, nt, τ, ‹_›, _, ls, (e U a j ok l).2⟩, ?_⟩
  obtain ⟨ι, _, μ, x, e₁, e⟩ := h
  obtain ⟨s, ns, m⟩ := cancel_at (p := p) μ x hN (nd N hN reg)
  obtain ⟨s, rfl⟩ := su s
  obtain ⟨r, d, y, eq⟩ := Submodule.mem_span_set'.1 (m _ (mem_coefs l a j))
  choose U' a' j' l' hy using fun i => (y i).2
  exact ⟨s, ns, Fin r, inferInstance, fun i => surjInv su (d i * g t), fun i => ⟨_, admissible_letter_of_regular dp le hN reg (l' i) (a' i) (j' i)⟩, by
    simp only [RingHom.comp_apply, surjInv_eq su, sm, mul_smul, e₁, e, hy, eq]⟩

theorem Mult.divides (h : Mult κ (g t) (w * Θ) ρ₁ ρ) (reg : 𝔷.Reg S κ T ⊥) {π : Q →+* B} (_ : IsLocalHom (π.comp g)) {j : B →+* R} (un : IsUnit (j (π (g t))))
    (f' f : 𝔷.Kind × MC.ThetaCoefficientIndex D.K → R) (kp : Keeps (φ.comp g) ρ ρ₁ (j.comp (π.comp g)) (f' ·.1) (f ·.1)) {μ μ' : 𝔸 B T.LevelClassGroup} (e' : ∀ U a k, j (co μ' U a k) = f' (κ, ⟨T, U, a, k⟩))
    (e : (∃ K, ∀ U a k, f (κ, ⟨T, U, a, k⟩) = K * j (co μ U a k)) ∨ ∀ U a k, co μ U a k = π (co Θ U a k)) : Divides j μ μ' := by
  have : IsLocalHom π := ⟨su.forall.2 fun x u => (IsUnit.of_map (π.comp g) x u).map g⟩
  have ok (U a k) := admissible_letter_of_regular dp le (by simp) reg (U := U) bot_le a k
  obtain ⟨τ, _, l, ν, q⟩ := h.letters dp le sm su (by simp) reg
  refine FaceGluing.divides (p := p) un (measureRingMap π w) (measureRingMap π Θ) (fun i => measureRingMap π (ν i)) (fun i => f (l i).1) (fun U a k => ?_)
    (e.imp (Exists.imp fun K e U a k => ?_) (by simp only [CancellationLemmas₂.coeff_measureMap]; exact id))
  · have := kp ⟨_, ok U a k⟩ t 0 τ _ l (Eq.trans (by rw [map_zero, zero_smul, add_zero]) (q U a k (ok U a k) bot_le).2)
    simpa only [RingHom.comp_apply, surjInv_eq su, map_zero, zero_mul, add_zero, e', ← (measureRingMap π).map_mul, CancellationLemmas₂.coeff_measureMap] using this
  · have := kp ⟨_, ok U a k⟩ 0 1 τ _ l (Eq.trans (by rw [map_zero, zero_smul, zero_add, map_one, one_smul]) (q U a k (ok U a k) bot_le).1)
    simpa only [RingHom.comp_apply, surjInv_eq su, map_zero, zero_mul, zero_add, map_one, one_mul, e, CancellationLemmas₂.coeff_measureMap] using this.symm
end

theorem noDiv_other {J θ} {g : 𝕋 (OO W) D.K n →+* Q} [IsLocalHom g] {𝔮 : Ideal Q} [𝔮.IsPrime] (o : Other (S := S) 𝔷 J (𝔮.comap g) θ) (le : 𝔷.X κ ⊔ S ≤ T) {Θ : 𝔸 Q T.LevelClassGroup}
    (h : ∀ U a j, co Θ U a j = g (θ (𝔷.op n S (κ, ⟨T, U, a, j⟩)))) {N} (hN : N ∈ [⊥, CommGroup.torsion T.LevelClassGroup]) (reg : 𝔷.Reg S κ T N) : NoDiv N 𝔮 Θ := fun ν => by
  obtain ⟨A, _, _, π, su, rfl⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (π : Q →+* A), Surjective π ∧ RingHom.ker π = 𝔮 :=
    ⟨Q ⧸ 𝔮, inferInstance, inferInstance, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have := isCNL_of_surjective_of_nontrivial π su
  have := su.isLocalHom
  have := o.reg κ T le N hN reg A (π.comp g) (measureRingMap π Θ) (measureRingMap π ν) inferInstance rfl fun c => (CancellationLemmas₂.coeff_measureMap ..).trans (congrArg π (h ..))
  simp only [← map_mul, CancellationLemmas₂.coeff_measureMap] at this
  exact this

end ArtinAllFields.EF.Rat.CompressionFaces.FaceGluing
