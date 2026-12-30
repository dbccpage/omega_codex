import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.BaseFieldEquality
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.FrobeniusOccurrence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DiagonalWeights
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.OrdinaryPath.CharpolyOfPower
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.OrdinaryPath.PadicGaloisTheory
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResiduallyTrivialTowers
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem fieldTower_trans {a b c : PField p} (h1 : IsGaloisTower₂ a b) (h2 : IsGaloisTower₂ b c) : IsGaloisTower₂ a c :=
  Relation.ReflTransGen.trans h1 h2

theorem field_le_of_tower₂ {a b : PField p} (h : IsGaloisTower₂ a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans hs.1

theorem root_mem (C : Const p) : C.B.j C.B.root ∈ UnramifiedQuadraticBase C :=
  IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)

theorem quadraticField_le_of_root_mem (C : Const p) {K : PField p} (h : C.B.j C.B.root ∈ K) : UnramifiedQuadraticBase C ≤ K :=
  IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 h)

theorem big_of_plain {C : Const p} {K : PField p} (hP : Plain K) (hK : UnramifiedQuadraticBase C ≤ K) : Big C K :=
  ⟨hK, fun s hs => hP.mu s hs⟩

theorem big_mono {C : Const p} {K K' : PField p} (h : Big C K) (le : K ≤ K') : Big C K' :=
  ⟨h.1.trans le, fun s hs => h.2 s (IntermediateField.fixingSubgroup_antitone le hs)⟩

theorem overS0_iff (C : Const p) (γ : PadicHodge.Γ p) :
    ThetaMeasures.CrystallinePath.OverS0 γ ↔ γ (C.B.j C.B.root) = C.B.j C.B.root := by
  unfold ThetaMeasures.CrystallinePath.OverS0
  rw [show ThetaMeasures.CrystallinePath.K0 p = UnramifiedQuadraticBase C from
    (rfl : ThetaMeasures.CrystallinePath.K0 p = ArtinAllFieldsProofs.CrystallinePath.K0 p).trans (ArtinAllFieldsProofs.CrystallinePath.k0_eq (p := p) C)]
  constructor
  · intro h; exact h _ (root_mem C)
  · intro h x hx
    have hz : Subgroup.zpowers γ ≤ MulAction.stabilizer (PadicHodge.Γ p) (C.B.j C.B.root) :=
      Subgroup.zpowers_le.2 (by rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h)
    have hF : UnramifiedQuadraticBase C ≤ IntermediateField.fixedField (Subgroup.zpowers γ) := by
      apply quadraticField_le_of_root_mem
      rw [IntermediateField.mem_fixedField_iff]
      intro f hf
      have := hz hf
      rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    exact ((IntermediateField.mem_fixedField_iff _ _).1 (hF hx)) γ (Subgroup.mem_zpowers γ)

theorem wt_eq_hodge (C : Const p) (w : ℕ) :
    (ThetaMeasures.CrystallinePath.wt C.h w : PadicHodge.Γ p → Fin C.N → ℤ) = hodge C w := by
  funext γ i
  unfold ThetaMeasures.CrystallinePath.wt hodge
  have hiff : (i.val = 0 ∧ ThetaMeasures.CrystallinePath.OverS0 γ) ↔ (i = 0 ∧ γ (C.B.j C.B.root) = C.B.j C.B.root) :=
    and_congr Fin.val_eq_zero_iff (overS0_iff C γ)
  by_cases hc : i = 0 ∧ γ (C.B.j C.B.root) = C.B.j C.B.root
  · rw [if_pos (hiff.2 hc), if_pos hc]
  · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]

theorem isLiftQ_mono {n : ℕ} {K K' : PField p} {V : PadicHodge.LRep p (n + 1)}
    (h : IsLiftQ (fun s : K.fixingSubgroup => (V s).val)) (le : K ≤ K') :
    IsLiftQ (fun s : K'.fixingSubgroup => (V s).val) := by
  have hle : K'.fixingSubgroup ≤ K.fixingSubgroup := IntermediateField.fixingSubgroup_antitone le
  refine ⟨fun g g' => h.mul ⟨g, hle g.2⟩ ⟨g', hle g'.2⟩, ?_, fun g i k => h.res ⟨g, hle g.2⟩ i k⟩
  exact h.cont.comp (f := fun s : K'.fixingSubgroup => (⟨s.1, hle s.2⟩ : K.fixingSubgroup))
    (continuous_subtype_val.subtype_mk _)

theorem map_sub_one_apply {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) (i k : Fin n) : (M.map f - 1) i k = f ((M - 1) i k) := by
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, map_sub]
  split_ifs <;> simp

theorem connects_symm {K : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {U U' : PadicHodge.LRep p (n + 1)}
    (h : Connects K m U U') : Connects K m U' U := by
  intro E₀ hE₀
  obtain ⟨E, hE, B, ρ, h1, h2, h3⟩ := h E₀ hE₀
  exact ⟨E, hE, B, ρ, h1, h2, fun W hW => h3 W (by rw [Set.pair_comm]; exact hW)⟩

theorem connects_left {K : PField p} [FiniteDimensional ℚ_[p] K] {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ}
    {U U' : PadicHodge.LRep p (n + 1)} (h : Connects K m U U') :
    IsCrys K m U ∧ IsLiftQ (fun s : K.fixingSubgroup => (U s).val) := by
  obtain ⟨E, -, B, ρ, hl, hc, hp⟩ := h K inferInstance
  obtain ⟨b, hb⟩ := hp U (Set.mem_insert _ _)
  obtain ⟨U₀, hU₀, hb₀⟩ := hc b
  have he : ∀ g ∈ K.fixingSubgroup, U₀ g = U g := fun g hg =>
    Units.ext ((hb₀ ⟨g, hg⟩).symm.trans (hb ⟨g, hg⟩))
  refine ⟨⟨PeriodModule.CrystallineRepresentationCongr.crys_congr he hU₀.1, fun γ => EichlerShimuraIwahori.DiagonalHodgeTateBasis.hasHodgeTateWeights_congr₂ he (hU₀.2 γ)⟩, ?_⟩
  obtain ⟨-, hm, hcont⟩ := hU₀.1.1
  refine ⟨fun a b' => ?_, ?_, fun g i k => ?_⟩
  · rw [← he _ (a * b').2, ← he _ a.2, ← he _ b'.2]
    exact congrArg Units.val (hm _ a.2 _ b'.2)
  · have : Continuous (fun s : K.fixingSubgroup => (U₀ s).val) := hcont.restrict
    exact this.congr fun s => by rw [he _ s.2]
  · have := b.lt _ (hl.res g i k)
    rw [← hb g, map_sub_one_apply]
    exact this

theorem connects_right {K : PField p} [FiniteDimensional ℚ_[p] K] {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ}
    {U U' : PadicHodge.LRep p (n + 1)} (h : Connects K m U U') :
    IsCrys K m U' ∧ IsLiftQ (fun s : K.fixingSubgroup => (U' s).val) :=
  connects_left (connects_symm h)

theorem isLiftQ_of_one {K : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {V : PadicHodge.LRep p (n + 1)}
    (hc : IsCrys K m V) (h1 : ∀ s ∈ K.fixingSubgroup, ∀ i j, ‖((V s).val - 1) i j‖ ≤ ‖(p : PadicAlgCl p)‖) :
    IsLiftQ (fun s : K.fixingSubgroup => (V s).val) := by
  obtain ⟨-, hm, hcont⟩ := hc.1.1
  have hp : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : ‖(algebraMap ℚ_[p] (PadicAlgCl p)) (p : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ := PadicAlgCl.norm_extends p _
    rw [map_natCast] at this
    rw [this, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  exact ⟨fun a b => congrArg Units.val (hm _ a.2 _ b.2), hcont.restrict,
    fun g i k => (h1 g g.2 i k).trans_lt hp⟩

theorem residueDegreeDvd_of_le {H H' : Subgroup (PadicHodge.Γ p)} {f : ℕ} (le : H' ≤ H) (h : EichlerShimuraIwahori.ResidueFieldDegreeDivides H' f) : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f :=
  ⟨h.1, fun x hx hn => h.2 x (fun g hg => hx g (le hg)) hn⟩

theorem residueDegreeDvd_mul {H : Subgroup (PadicHodge.Γ p)} {f : ℕ} (h : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (k : ℕ) (hk : 0 < k) : EichlerShimuraIwahori.ResidueFieldDegreeDivides H (f * k) := by
  refine ⟨Nat.mul_pos h.1 hk, fun x hx hn => ?_⟩
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using h.2 x hx hn
    have hy : ∀ g ∈ H, g (x ^ p ^ (f * k)) = x ^ p ^ (f * k) := fun g hg => by rw [map_pow, hx g hg]
    have hyn : ‖x ^ p ^ (f * k)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn
    have h1 := h.2 _ hy hyn
    have h2 := ih hk'
    have e : x ^ p ^ (f * (k + 1)) = (x ^ p ^ (f * k)) ^ p ^ f := by
      rw [← pow_mul, ← pow_add, Nat.mul_succ]
    rw [e, show (x ^ p ^ (f * k)) ^ p ^ f - x = ((x ^ p ^ (f * k)) ^ p ^ f - x ^ p ^ (f * k)) + (x ^ p ^ (f * k) - x) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem of_hasDeg {K : PField p} {f : ℕ} (hf : 0 < f) {s : PadicHodge.Γ p} (hs : s ∈ K.fixingSubgroup)
    (hd : HasDeg s f) : EichlerShimuraIwahori.ResidueFieldDegreeDivides K.fixingSubgroup f :=
  ⟨hf, fun x hx hn => by have := hd x hn; rwa [hx s hs] at this⟩

theorem residueDegreeDvd_resDeg (K : PField p) [FiniteDimensional ℚ_[p] K] : EichlerShimuraIwahori.ResidueFieldDegreeDivides K.fixingSubgroup (resDeg K) := by
  have hne : {f | 0 < f ∧ ∃ s ∈ K.fixingSubgroup, HasDeg s f}.Nonempty := exists_hasDeg K
  obtain ⟨hf, s, hs, hd⟩ := Nat.sInf_mem hne
  exact of_hasDeg hf hs hd

theorem frobeniusMatrix_restrict₂ {N : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p N} {f : ℕ} {A : Matrix (Fin N) (Fin N) (PadicHodge.Qp p)}
    (le : H' ≤ H) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H' ρ f A := by
  obtain ⟨W, hW, h2⟩ := h
  exact ⟨W, fun g hg => hW g (le hg), h2⟩

end ArtinAllFieldsProofs.ResiduallyTrivialTowers
