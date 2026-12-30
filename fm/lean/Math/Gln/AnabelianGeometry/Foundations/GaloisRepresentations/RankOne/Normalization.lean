import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.RankOne.Determinant
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.RankOne.CharacterLogarithm
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.NrmB
open FrobeniusDegreeDensity GeometricSubgroupClosure FibrationGenerators PushforwardCyclotomicCharacter NrmA GenericPurity
variable {ka : Type} [Field ka] [Finite ka] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
omit [Algebra ka A] in
theorem opn {m : ℕ} (hm : 1 ≤ m) : IsOpen (ConstantsFixingSubgroup₃ ka A m : Set (FractionFieldGaloisGroup A)) := by
  have hq : 1 < Nat.card ka ^ m := Nat.one_lt_pow (by omega) Finite.one_lt_card
  have : (ConstantsFixingSubgroup₃ ka A m : Set (FractionFieldGaloisGroup A)) = ⋂ x ∈ {x | (X ^ Nat.card ka ^ m - X : (FractionFieldClosure A)[X]).IsRoot x}, {g : FractionFieldGaloisGroup A | g x = x} := by
    ext g; simp [sub_eq_zero]; rfl
  rw [this]
  exact (finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero _ hq)).isOpen_biInter fun x _ => SpecializationOpenStabilizer.stab_open x
theorem chr {c : ℕ} {F : FractionFieldGaloisGroup A} (c1 : 1 ≤ c) (c2 : Deg ka F c) (c4 : ∀ H : Subgroup (FractionFieldGaloisGroup A), IsClosed (H : Set (FractionFieldGaloisGroup A)) → G0 A ≤ H → F ∈ H → ∀ g, g ∈ H)
    (u : (PadicAlgCl l)ˣ) (hu : ‖u.val‖ = 1) : ∃ η : FractionFieldGaloisGroup A →* PadicAlgCl l, ⇑η ∈ Gd l (FractionFieldGaloisGroup A) ∧ η F = u ∧ ∀ g ∈ G0 A, η g = 1 := by
  let E := IntermediateField.adjoin ℚ_[l] {u.val}
  have hE : FiniteDimensional ℚ_[l] E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have := NrmA.cpt E
  let v : NormOneUnits₂ E := ⟨u, IntermediateField.mem_adjoin_simple_self _ _, hu⟩
  let φ : NormOneUnits₂ E →* PadicAlgCl l := (Units.coeHom _).comp (NormOneUnits₂ E).subtype
  have hφ : Continuous φ := Units.continuous_val.comp continuous_subtype_val
  let H := (Subgroup.zpowers (F, v) ⊔ (G0 A).prod ⊥).topologicalClosure
  have h1 : (F, v) ∈ H := Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
  have h2 : ∀ g ∈ G0 A, (g, 1) ∈ H := fun g hg => Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right ⟨hg, rfl⟩)
  have : CompactSpace H := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  let q : H →* FractionFieldGaloisGroup A := (MonoidHom.fst _ _).comp H.subtype
  have qc : Continuous q := continuous_fst.comp continuous_subtype_val
  have qs : Function.Surjective q := c4 q.range (isCompact_range qc).isClosed (fun g hg => ⟨⟨_, h2 g hg⟩, rfl⟩) ⟨⟨_, h1⟩, rfl⟩
  let σ : H →* NormOneUnits₂ E := (MonoidHom.snd _ _).comp H.subtype
  have hk : q.ker ≤ σ.ker := fun p (hp : p.1.1 = 1) => Subtype.ext (Units.ext (eq_of_forall_dist_le fun ε h0 => by
    obtain ⟨V, _, m, m1, m2, m3, m4⟩ := pw φ hφ h0
    have cm := Nat.mul_pos c1 m1
    have : H ≤ Subgroup.zpowers (F, v) ⊔ (ConstantsFixingSubgroup₃ ka A (c * m)).prod V := Subgroup.topologicalClosure_minimal _
      (sup_le_sup_left (Subgroup.prod_mono (fun g hg => (mem_iff cm (deg_zero.2 hg)).2 (dvd_zero _)) bot_le) _)
      (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right ((opn cm).prod m2)))
    obtain ⟨_, ⟨k, rfl⟩, w, ⟨w1, w2⟩, e⟩ := Subgroup.mem_sup_of_normal_right.1 (this p.2)
    have e1 : F ^ k * w.1 = 1 := (congrArg Prod.fst e).trans hp
    have e2 : v ^ k * w.2 = σ p := congrArg Prod.snd e
    have e3 : F ^ k ∈ ConstantsFixingSubgroup₃ ka A (c * m) := eq_inv_of_mul_eq_one_left e1 ▸ inv_mem w1
    have e4 : (m : ℤ) ∣ k := Int.natCast_dvd.2 (Nat.dvd_of_mul_dvd_mul_left c1 ((mem_iff cm (FrobeniusDegreeDensity.deg_pow c2 _)).1 (by
      rcases Int.natAbs_eq k with h | h <;> rw [h] at e3 <;> simpa only [zpow_natCast, zpow_neg, inv_mem_iff] using e3)))
    obtain ⟨j, rfl⟩ := e4
    rw [dist_eq_norm]
    exact (m3 _ (e2 ▸ mul_mem (by rw [mul_comm, zpow_mul, zpow_natCast]; exact m4 _) w2)).le))
  have h : ∀ g, q.liftOfSurjective qs ⟨σ, hk⟩ (q g) = σ g := fun g => q.liftOfRightInverse_comp_apply _ _ _ g
  generalize q.liftOfSurjective qs ⟨σ, hk⟩ = ρ at h
  refine ⟨φ.comp ρ, ⟨hφ.comp ?_, E, hE, fun g => (ρ g).2.1⟩, congrArg φ (h ⟨_, h1⟩), fun g hg => congrArg φ (h ⟨_, h2 g hg⟩)⟩
  rw [(qc.isClosedMap.isQuotientMap qc qs).continuous_iff]
  exact (continuous_snd.comp continuous_subtype_val).congr fun g => (h g).symm
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.NrmB
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open FrobeniusDegreeDensity DetA FibrationGenerators NrmA NrmB GenericPurity
theorem nrm_of (h1 : WeightZeroRankOne) : Nrm := by
  intro ka kb _ _ _ l _ A _ _ _ a R hb hN hR hs
  have := hb.1
  obtain ⟨c, F, c1, c2, c3, c4⟩ := gen hb hN
  obtain ⟨m, m1, m2⟩ := GeometricDeterminant.geo_det h1 hb hN R hR
  have cd := Nat.mul_pos c1 hs.1
  obtain ⟨ga, hga⟩ := IsAlgClosed.exists_pow_nat_eq (GenericPurity.M R F⁻¹).det cd
  have n1 : ‖ga‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) cd.ne').1 (by
    rw [← norm_pow, hga]; exact nm (Matrix.detMonoidHom.comp (GenericPurity.M R)) (continuous_matrix R.cont).matrix_det _)
  have g0 : ga ≠ 0 := norm_pos_iff.1 (by simp [n1])
  obtain ⟨η, e1, e2, e3⟩ := chr c1 c2 c4 (Units.mk0 ga g0 ^ c) (by simp [n1])
  have e2 : η F = ga ^ c := by simpa using e2
  have e4 : ∀ g, η g * η g⁻¹ = 1 := fun g => by rw [← map_mul]; simp
  let R₀ : LadicGaloisSystem l A := mk ⟨⟨fun g => η g • GenericPurity.M R g, by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩ fun i j => mul_mem e1 (gm R i j)
  have e5 : ∀ g, η g⁻¹ • η g • GenericPurity.M R g = GenericPurity.M R g := fun g => by rw [smul_smul, mul_comm, e4, one_smul]
  refine ⟨ga, R₀, rfl, g0, ⟨hs.1, eq_top_iff.2 (hs.2.ge.trans (Submodule.span_le.2 ?_))⟩, fd c4 R₀ m1 (fun g hg => ?_) ?_, fun z hz g hg => Units.ext ?_, fun g n hg => ?_⟩
  · rintro _ ⟨g, rfl⟩
    exact Set.mem_of_eq_of_mem (e5 g).symm (Submodule.smul_mem (Submodule.span _ (Set.range fun g => (R₀.ρ g).val)) (η g⁻¹) (Submodule.subset_span ⟨g, rfl⟩) :)
  · show (η g • GenericPurity.M R g).det ^ m = 1
    rw [e3 g hg, one_smul]; exact m2 g hg
  · show (η F • GenericPurity.M R F).det ^ m = 1
    rw [Matrix.det_smul, e2, ← pow_mul, Fintype.card_fin, hga, ← Matrix.det_mul, ← map_mul]; simp
  · show η g • GenericPurity.M R g = 1
    rw [e3 g (deg_zero.1 (PtsA.deg hg)), M_one.1 (hR z hz g hg), one_smul]
  · obtain ⟨k, w, hw, rfl, e⟩ := c3 g n hg
    have : ga ^ (c * k) = η g⁻¹⁻¹ := by simp [e, e2, e3 w hw, pow_mul]
    rw [this]; exact (e5 _).symm
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
