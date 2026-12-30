import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.OrthonormalFamilies

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

def unitBallSubring₄ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] : Subring CC where
  carrier := {z | ‖z‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by change ‖-a‖ ≤ 1; rwa [norm_neg]

def algebraicClosureIntegers₂ (K : Subfield CC) : Type := (unitBallSubring₄ CC).comap (algebraMap (algebraicClosure K CC) CC)

def subfieldUnitBall (K : Subfield CC) : Type := (unitBallSubring₄ CC).comap K.subtype

instance instCommRingAlgClosureIntegers (K : Subfield CC) : CommRing (algebraicClosureIntegers₂ K) :=
  inferInstanceAs (CommRing ((unitBallSubring₄ CC).comap (algebraMap (algebraicClosure K CC) CC)))

instance instCommRingSubfieldUnitBall (K : Subfield CC) : CommRing (subfieldUnitBall K) :=
  inferInstanceAs (CommRing ((unitBallSubring₄ CC).comap K.subtype))

instance instAlgebraUnitBallAlgClosureIntegers (K : Subfield CC) : Algebra (subfieldUnitBall K) (algebraicClosureIntegers₂ K) :=
  RingHom.toAlgebra
    { toFun := fun a => ⟨algebraMap K (algebraicClosure K CC) a.1, a.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }

instance instTopologicalSpaceAlgClosureIntegers (K : Subfield CC) : TopologicalSpace (algebraicClosureIntegers₂ K) := ⊥

instance instDiscreteTopologyAlgClosureIntegers (K : Subfield CC) : DiscreteTopology (algebraicClosureIntegers₂ K) := ⟨rfl⟩

def algebraicClosureMaxIdeal (K : Subfield CC) : Ideal (algebraicClosureIntegers₂ K) where
  carrier := {b | ‖(b.1 : CC)‖ < 1}
  add_mem' := fun ha hb => ultrametric_norm_add_lt₄ ha hb
  zero_mem' := by change ‖(0 : CC)‖ < 1; simp
  smul_mem' := fun c b hb => by
    change ‖(c.1 : CC) * (b.1 : CC)‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans_lt hb

instance instIsPrimeAlgClosureMaxIdeal (K : Subfield CC) : (algebraicClosureMaxIdeal K).IsPrime where
  ne_top' := fun h => by
    have : (1 : algebraicClosureIntegers₂ K) ∈ algebraicClosureMaxIdeal K := by rw [h]; trivial
    change ‖(1 : CC)‖ < 1 at this
    simp at this
  mem_or_mem' := fun {a b} h => by
    change ‖(a.1 : CC) * (b.1 : CC)‖ < 1 at h
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    rw [norm_mul] at h
    exact absurd (one_le_mul_of_one_le_of_one_le (not_lt.1 h1) (not_lt.1 h2)) (not_le.2 h)

theorem map_mem_algebraicClosure_of_map_mem (K : Subfield CC) (σ : CC ≃+* CC) (hK : ∀ a ∈ K, σ a ∈ K) (z : CC)
    (hz : z ∈ algebraicClosure K CC) : σ z ∈ algebraicClosure K CC :=
  mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 hz).ringHom_of_comp_eq
    ((σ.toRingHom.comp K.subtype).codRestrict K (fun a => hK a a.2)) σ.toRingHom
    (RingHom.injective _) (by ext; rfl))

def algebraicClosureIntegersEquiv (K : Subfield CC) (σ : CC ≃+* CC) (hn : ∀ c, ‖σ c‖ = ‖c‖) (h1 : ∀ a ∈ K, σ a ∈ K)
    (h2 : ∀ a ∈ K, σ.symm a ∈ K) : algebraicClosureIntegers₂ K ≃+* algebraicClosureIntegers₂ K where
  toFun b := ⟨⟨σ b.1, map_mem_algebraicClosure_of_map_mem K σ h1 _ b.1.2⟩, (hn _).trans_le b.2⟩
  invFun b := ⟨⟨σ.symm b.1, map_mem_algebraicClosure_of_map_mem K σ.symm h2 _ b.1.2⟩, by
    change ‖σ.symm b.1‖ ≤ 1
    rw [← hn, RingEquiv.apply_symm_apply]; exact b.2⟩
  left_inv b := Subtype.ext (Subtype.ext (σ.symm_apply_apply _))
  right_inv b := Subtype.ext (Subtype.ext (σ.apply_symm_apply _))
  map_mul' a b := Subtype.ext (Subtype.ext (map_mul σ _ _))
  map_add' a b := Subtype.ext (Subtype.ext (map_add σ _ _))

theorem exists_isometric_aut_fixing_residue_eq {p : ℕ} [Fact p.Prime] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (K : Subfield CC) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hKc : IsClosed (K : Set CC))
    (hd : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ) (σ : CC ≃+* CC) (hn : ∀ c, ‖σ c‖ = ‖c‖)
    (h1 : ∀ a ∈ K, σ a ∈ K) (h2 : ∀ a ∈ K, σ.symm a ∈ K)
    (h3 : ∀ a ∈ K, ‖a‖ ≤ 1 → ‖σ a - a‖ < 1) :
    ∃ t : CC ≃+* CC, (∀ c, ‖t c‖ = ‖c‖) ∧ (∀ a ∈ K, t a = a) ∧
      ∀ w : CC, ‖w‖ ≤ 1 → ‖σ w - t w‖ < 1 := by
  have : IsGalois K (algebraicClosure K CC) := {}
  have hext : ∀ g : Gal(algebraicClosure K CC/K), ∃ t : CC ≃+* CC, (∀ c, ‖t c‖ = ‖c‖) ∧
      ∀ z : algebraicClosure K CC, t z = g z := by
    intro g
    refine AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isometric_embedding_extension p CC K K (algebraicClosure K CC).toSubfield
      ((algebraMap (algebraicClosure K CC) CC).comp g.toRingEquiv.toRingHom) hp
      (fun a ha => (algebraicClosure K CC).algebraMap_mem ⟨a, ha⟩) hKc hd hd (fun z hz => ?_)
      (fun a ha => ?_) (fun b hb => ⟨⟨b, (algebraicClosure K CC).algebraMap_mem ⟨b, hb⟩⟩, hb,
        congrArg Subtype.val (g.commutes ⟨b, hb⟩)⟩)
    · obtain ⟨q, hq0, hq⟩ := mem_algebraicClosure_iff.1 hz
      exact ⟨q.map (algebraMap K CC), (Polynomial.map_ne_zero_iff (algebraMap K CC).injective).2 hq0,
        fun n => by rw [Polynomial.coeff_map]; exact (q.coeff n).2,
        by rw [Polynomial.eval_map, ← Polynomial.aeval_def, hq]⟩
    · exact congrArg (fun z : algebraicClosure K CC => ‖(z : CC)‖) (g.commutes ⟨a, ha⟩)
  choose ext hext1 hext2 using hext
  let _ : MulSemiringAction Gal(algebraicClosure K CC/K) (algebraicClosureIntegers₂ K) :=
    { smul := fun g b => ⟨g b.1, by
        change ‖((g b.1 : algebraicClosure K CC) : CC)‖ ≤ 1
        rw [← hext2, hext1]; exact b.2⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun g => Subtype.ext (map_zero g)
      smul_add := fun g _ _ => Subtype.ext (map_add g _ _)
      smul_one := fun g => Subtype.ext (map_one g)
      smul_mul := fun g _ _ => Subtype.ext (map_mul g _ _) }
  have : SMulCommClass Gal(algebraicClosure K CC/K) (subfieldUnitBall K) (algebraicClosureIntegers₂ K) :=
    ⟨fun g a b => Subtype.ext ((map_mul g _ _).trans (congrArg (· * g b.1) (g.commutes a.1)))⟩
  have : ContinuousSMul Gal(algebraicClosure K CC/K) (algebraicClosureIntegers₂ K) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun b => by
      convert stabilizer_isOpen_of_isIntegral (K := K) b.1 using 1
      ext g
      exact Subtype.ext_iff
  have : Algebra.IsInvariant (subfieldUnitBall K) (algebraicClosureIntegers₂ K) Gal(algebraicClosure K CC/K) := ⟨fun b hb => by
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) b.1).2
      fun g => congrArg Subtype.val (hb g)
    refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
    have := b.2
    rw [← ha] at this
    exact this⟩
  have hQ : algebraicClosureMaxIdeal K = (algebraicClosureMaxIdeal K).map (algebraicClosureIntegersEquiv K σ hn h1 h2 : algebraicClosureIntegers₂ K →+* algebraicClosureIntegers₂ K) := by
    rw [Ideal.map_comap_of_equiv]
    ext b
    change ‖(b.1 : CC)‖ < 1 ↔ ‖σ.symm b.1‖ < 1
    rw [← hn (σ.symm _), RingEquiv.apply_symm_apply]
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := Gal(algebraicClosure K CC/K)) ((algebraicClosureMaxIdeal K).under (subfieldUnitBall K)) (algebraicClosureMaxIdeal K)
    (AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv _ _ (algebraicClosureIntegersEquiv K σ hn h1 h2) hQ) (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq.2 (h3 _ a.1.2 a.2)))
  refine ⟨ext g.1, hext1 _, fun a ha => (hext2 g.1 (algebraMap K _ ⟨a, ha⟩)).trans
    (congrArg Subtype.val (g.1.commutes ⟨a, ha⟩)), fun w hw => ?_⟩
  obtain ⟨z, hz, hwz⟩ := Metric.mem_closure_iff.1 (hd ▸ Set.mem_univ w) 1 one_pos
  rw [dist_eq_norm] at hwz
  have hz1 : ‖z‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max w (-(w - z))
    rw [show w + -(w - z) = z by ring, norm_neg] at this
    exact this.trans (max_le hw hwz.le)
  let b : algebraicClosureIntegers₂ K := ⟨⟨z, mem_algebraicClosure_iff.2 (AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isAlgebraic_of_isAlgebraicOverSubfield K z hz)⟩, hz1⟩
  have h4 : algebraicClosureIntegersEquiv K σ hn h1 h2 b - g.1 • b ∈ algebraicClosureMaxIdeal K :=
    Ideal.Quotient.eq.1 (DFunLike.congr_fun hg (Ideal.Quotient.mk _ b)).symm
  have h5 : ‖σ z - ext g.1 z‖ < 1 := by rw [hext2 g.1 b.1]; exact h4
  have e : σ w - ext g.1 w = σ (w - z) + (σ z - ext g.1 z) - ext g.1 (w - z) := by
    rw [map_sub, map_sub]; ring
  rw [e]
  exact ultrametric_norm_sub_lt₃ (ultrametric_norm_add_lt₄ (by rwa [hn]) h5) (by rwa [hext1])

end AbsoluteGrothendieck.GaussFieldAbelConverse.Ch

end
