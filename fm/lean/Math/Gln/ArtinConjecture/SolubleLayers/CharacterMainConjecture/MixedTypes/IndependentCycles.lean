import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.LocalCycles
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DualExponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WeightZeroHomomorphisms
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
noncomputable section
namespace ArtinSoluble.C.Mix.ValuationRingPoints
open Lines MatRep Function
open PadicHodge (Qp Γ)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S T U : Set (Place p)} {w z : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {R R' σ : Type} [CommRing R] [CommRing R'] [Fintype σ] [DecidableEq σ] {Q : σ → Marked p} {χ : Z.Twist K} {c : fr.Vec (𝕌 p)}

variable (W) in
theorem isCont_emb {X : Type} [TopologicalSpace X] {h : X → Qp p} (a : ArtinSoluble.IsCont ℤ_[p] h) : ArtinSoluble.IsCont W fun x => emb (h x) := by
  have key : ∀ (R : Type) [CommRing R] [Algebra W R] (e : Qp p →+* R), (∀ a, e (algebraMap ℤ_[p] _ a) = algebraMap W R (algebraMap _ W a)) →
      ArtinSoluble.IsCont W fun x => e (h x) := fun R _ _ e he => by
    let _ := ((algebraMap W R).comp (algebraMap ℤ_[p] W)).toAlgebra
    have : IsScalarTower ℤ_[p] W R := .of_algebraMap_eq fun _ => rfl
    refine (a.map (AlgHom.toLinearMap ⟨e, he⟩)).extend ?_
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_comap, map_natCast]
    exact PComplete.mem_maximalIdeal p W
  exact key _ _ fun a => by rw [Coef.zp]; rfl

variable (W) in
theorem univ_map (a : IsPt S χ) (hS : IsLevel K S) : (univ K S W).map (ev S W χ).toRingHom = ofChar (up χ) :=
  MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [a.ev_of hS]

variable (W) in
theorem isRep_up (a : IsPt S χ) (hS : IsLevel K S) : (ofChar (up χ)).IsRep W S :=
  ⟨PComplete.mem_maximalIdeal p W, fun _ _ => (isCont_emb W (P.isCont_char χ)).congr (by simp [up]),
    fun g hg => by rw [← univ_map W a hS, MatRep.map_apply, (isRep_universalChar W hS).unr g hg]; exact Matrix.map_one _ (map_zero _) (map_one _)⟩

theorem H_eq (i) : fr.H i = K.toSubgroup.comap (C.Lev.decHom B (fr.base i)) := Subgroup.closure_eq (K.toSubgroup.comap (C.Lev.decHom B (fr.base i)))

variable (fr χ) in
theorem exists_local (i) : ∃ d : fr.H i →* ↥((fr.place i).D ⊓ K.toSubgroup), Topology.IsQuotientMap d ∧ (∀ s : fr.H i, (d s).1 = decAt B (fr.base i) s) ∧
    ∀ s : fr.H i, fr.loc χ i s = χ (Subgroup.inclusion inf_le_right (d s)) := by
  rw [H_eq]
  have : CompactSpace (K.toSubgroup.comap (C.Lev.decHom B (fr.base i))) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ (C.Lev.decHom_open K B _)).isCompact
  have mem : ∀ g, g ∈ (fr.place i).D ↔ fr.base i * g * (fr.base i)⁻¹ ∈ (B.place 1).D := fun g => by rw [Frame.place, Place.mem_D_smul, inv_inv]
  refine ⟨((C.Lev.decHom B (fr.base i)).comp (Subgroup.subtype _)).codRestrict _ fun s => ⟨(mem _).mpr (by simpa [C.Lev.decHom_apply, mul_assoc] using B.dec_mem_D 1 s), s.2⟩,
    .of_surjective_continuous (fun g => ?_) (((C.Lev.decHom_cont _).comp continuous_subtype_val).subtype_mk _), fun _ => rfl, fun s => congrArg χ (inK_of_mem s.2)⟩
  obtain ⟨s, e⟩ := B.exists_dec 1 ((mem _).mp g.2.1)
  replace e : C.Lev.decHom B (fr.base i) s = g := by simp [C.Lev.decHom_apply, e, mul_assoc]
  exact ⟨⟨s, Subgroup.mem_comap.mpr (e ▸ g.2.2)⟩, Subtype.ext e⟩

theorem isCycle_of_blochKato (hp : p ≠ 2) (h : fr.BK .univ χ c) (i) : Gal.IsCycle (ofChar (up χ)) (fr.place i).D (c i) := by
  suffices (fun s => (fr.loc χ i s : Qp p) - 1) ∈ fr.sub .univ χ i by
    refine ⟨h.mem i, ?_⟩
    rw [← h.kill i (fun g => χ (inK _ g) - 1) this, Gal.evalChainOnCocycle]
    exact val_congr fun g _ => by rw [cobd_eq]; simp [up]
  have m : fr.place i ∈ above p .univ := base_mem_above.mpr trivial
  obtain ⟨d, q, -, e⟩ := exists_local fr χ i
  have ct : Continuous fun s : fr.H i => fr.loc χ i s := by
    simp only [e]; exact (map_continuous χ).comp (q.continuous.subtype_val.subtype_mk _)
  have ch : P.IsChar (fr.H i) (fr.loc χ i) := ⟨fun a ha b hb => by simpa only [map_mul, ← e, Subgroup.coe_mul] using e (⟨a, ha⟩ * ⟨b, hb⟩),
    continuousOn_iff_continuous_restrict.mpr (Units.continuous_val.comp ct)⟩
  have z1 : (fun s => (fr.loc χ i s : Qp p) - 1) ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i)) :=
    ⟨fun a ha b hb => by simp [ch.1 a ha b hb, P.ofChar, P.twist]; ring,
      fun φ => ((ch.2.sub (continuousOn_const (c := 1))).mul_const (φ 1)).congr fun g _ => by beta_reduce; rw [← smul_eq_mul, ← map_smul]; simp⟩
  rw [Frame.sub, if_pos m]
  refine ⟨z1, fun z s hs => ?_⟩
  obtain ⟨j, hj⟩ := (h.hyp i s).1 m hs
  obtain ⟨L, Ω, -, a, b⟩ := expStar_linear (z := z) hp (by rw [H_eq]; exact C.Lev.decHom_open K B _) ch hj
  exact (b _ z1).trans (by rw [a _ ⟨1, by simp [P.ofChar, P.twist]⟩]; simp)

variable (W) in
theorem dual_of_spans {I} (h : fr.Spans I χ c) (i) :
    ∃ k ∈ (ofChar (up χ)).localOneCocycles W (fr.place i), ∀ j, fr.place j = fr.place i → Gal.evalChainOnCocycle (c j) k = if j = i then 1 else 0 := by
  classical
  let L : (𝔾 p → 𝕌 p) →ₗ[𝕌 p] Fin fr.n → 𝕌 p := .pi fun j => if fr.base j = fr.base i then ValuationRingPoints.lin (c j) else 0
  suffices Pi.single i 1 ∈ (localCocycleFunctions (fr.place i) W (ofChar (up χ))).map L by
    obtain ⟨_, ⟨k, hk, rfl⟩, e⟩ := this
    refine ⟨k, hk, fun j hj => ?_⟩
    have := congrFun e j
    rwa [LinearMap.pi_apply, if_pos (base_eq hj), Pi.single_apply] at this
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun φ hφ => ?_
  refine (if_pos rfl).symm.trans (congrFun (h.indep i (fun j => if fr.base j = fr.base i then φ (Pi.single j 1) else 0) (fun _ => (if_neg ·)) fun k hk => ?_) i)
  obtain ⟨d, q, ed, e⟩ := exists_local fr χ i
  have : CompactSpace ↥((fr.place i).D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.mp ((fr.place i).isClosed_D.inter K.isClosed).isCompact
  have mul : ∀ a b : ↥((fr.place i).D ⊓ K.toSubgroup), k ↑(a * b) = k a + χ (Subgroup.inclusion inf_le_right a) * k b := q.surjective.forall₂.mpr fun a b => by
    rw [← map_mul, ed, ed, ed, ← e]; exact hk.1 a a.2 b b.2
  have ct := isCont_emb W (P.isCont_cocycle (G := ↥((fr.place i).D ⊓ K.toSubgroup)) (fun a => (χ (Subgroup.inclusion inf_le_right a) : Qp p) • 1) (c := (k ·)) mul
    fun φ => q.continuous_iff.mpr ((hk.2 φ).restrict.congr fun s => by simp [ed]))
  have := (Submodule.mem_dualAnnihilator _).mp hφ _ ⟨_, ⟨fun g _ => emb (k g), ⟨fun a b => funext fun _ => by
    rw [lin_eq, mul, map_add, map_mul]; exact congrArg (_ + · * _) (ofChar_apply (up χ) (Subgroup.inclusion inf_le_right a) () ()).symm, .pi fun _ => ct, nofun⟩, rfl⟩, rfl⟩
  rw [pi_eq_sum_univ' (L _), map_sum] at this
  refine (Finset.sum_congr rfl fun j _ => ?_).trans this
  rw [map_smul, LinearMap.pi_apply, mul_comm]
  split_ifs with hj
  · refine congrArg (· * _) (val_congr fun g hg => ?_)
    have m : g ∈ (fr.place i).D ⊓ K.toSubgroup := by rw [Frame.place, ← hj]; exact h.mem j g hg
    simp [inK_of_mem m]
  · simp

end ArtinSoluble.C.Mix.ValuationRingPoints
