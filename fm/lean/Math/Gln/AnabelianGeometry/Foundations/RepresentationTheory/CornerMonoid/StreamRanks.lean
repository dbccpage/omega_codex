import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.RangeMinimality

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

section
variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem latticeWordOperator_wordRepeat (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) (n : ℕ) :
    LatticeWordOperator Md hAx κ (WordRepeat n u) = ((Md.ModelWordOperator κ u).restrict (wordOperator_mem_lattice₂ Md hAx κ u)) ^ n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [latticeWordOperator_coe, RestrictPowFactorial.restrict_pow_coe, wordOperator_wordRepeat]

theorem exists_wordRepeat_range_eq_stable_part (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (hfin : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ))
    (u : List Sg) (hu : u ≠ []) : ∃ n, 1 ≤ n ∧
    (LinearMap.range (LatticeWordOperator Md hAx 1 (WordRepeat n u))).map (Md.L 1).subtype =
      StabOn (Md.ModelWordOperator 1 u) (Md.L 1) := by
  obtain ⟨N₀, hN⟩ := RestrictPowFactorial.idempotent_factorial_powers W p Sg Md hAx hfin u hu 1 (wordOperator_mem_lattice₂ Md hAx 1 u)
  refine ⟨Nat.factorial N₀, Nat.factorial_pos N₀, ?_⟩
  rw [latticeWordOperator_wordRepeat]
  exact (hN N₀ le_rfl).2

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
  {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
  {G PP : Type} {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la)

theorem range_targetComponent_lifted_word [NeZero (qq X)] (j j' : Fin X.J) (lift : SiV X → LetterTuple X) (Sv : Set (SiV X))
    (hl : ∀ d ∈ Sv, lift d ∈ Slj X j) (hlj : ∀ d, prj X j' (lift d) = d)
    (u : List (SiV X)) (hu : u ≠ []) (hSu : ∀ d ∈ u, d ∈ Sv) :
    letI : Field (PowerQuotientRing W0 (p : W0) 1) := H.hk0.toField
    Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (JointTargetComponent (MinRankIdempotent H j 1) j')) ≤
      Module.finrank (PowerQuotientRing W0 (p : W0) 1) (StabOn (Mv.ModelWordOperator 1 u) (Mv.L 1)) := by
  letI : Field (PowerQuotientRing W0 (p : W0) 1) := H.hk0.toField
  obtain ⟨n, hn, hst⟩ := exists_wordRepeat_range_eq_stable_part Mv H.hv (fun κ hκ => (H.hf0 κ hκ).1) u hu
  set U := (WordRepeat n u).map lift with hU
  have hUne : U ≠ [] := by simpa [hU] using wordRepeat_ne n hn u hu
  have hUS : ∀ d ∈ U, d ∈ Slj X j := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact hl d' (hSu d' (wordRepeat_mem n u d' hd'))
  have hz := FinitePowFactorialPeriod.FFa_of_word (JointWordImage H) (Slj X j) U hUne hUS
  have hle := range_minRankIdempotent_le_map_range H j j' _ hz
  have hUj : U.map (prj X j') = WordRepeat n u := by
    rw [hU, List.map_map]
    have : prj X j' ∘ lift = id := funext hlj
    rw [this, List.map_id]
  have hZ : JointTargetComponent (JointWordImage H 1 U) j' = LatticeWordOperator Mv H.hv 1 (WordRepeat n u) := by
    show LatticeWordOperator Mv H.hv 1 (U.map (prj X j')) = _
    rw [hUj]
  rw [hZ] at hle
  haveI := (H.hv.1 1).2.1
  calc Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (JointTargetComponent (MinRankIdempotent H j 1) j'))
      ≤ Module.finrank (PowerQuotientRing W0 (p : W0) 1) ((LinearMap.range (LatticeWordOperator Mv H.hv 1 (WordRepeat n u))).map
          (JointTargetComponent (MinRankIdempotent H j 1) j')) := Submodule.finrank_mono hle
    _ ≤ Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (LatticeWordOperator Mv H.hv 1 (WordRepeat n u))) :=
        Submodule.finrank_map_le _ _
    _ = Module.finrank (PowerQuotientRing W0 (p : W0) 1) ((LinearMap.range (LatticeWordOperator Mv H.hv 1 (WordRepeat n u))).map
          (Mv.L 1).subtype) :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _))
    _ = _ := by rw [hst]

theorem exists_word_minRankIdempotent_level_one_eq [NeZero (qq X)] (j : Fin X.J) :
    ∃ u : List (LetterTuple X), u ≠ [] ∧ (∀ d ∈ u, d ∈ Slj X j) ∧ MinRankIdempotent H j 1 = JointWordImage H 1 u := by
  obtain ⟨u, hu, hS, hE⟩ := (minRankIdempotent_spec H j).1 1
  exact ⟨u, hu, hS, hE 1 le_rfl⟩

theorem finrank_range_minRankIdempotent_self_eq_two [NeZero (qq X)] (j : Fin X.J) (hT : TgtV Mv) :
    letI : Field (PowerQuotientRing W0 (p : W0) 1) := H.hk0.toField
    Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (JointTargetComponent (MinRankIdempotent H j 1) j)) = 2 := by
  letI : Field (PowerQuotientRing W0 (p : W0) 1) := H.hk0.toField
  obtain ⟨⟨Lr, hLr, hfr, -, hbij, -, -, u0, hu0, hS0, hst0⟩, -⟩ := hT
  haveI := (H.hv.1 1).2.1
  apply le_antisymm
  · have := range_targetComponent_lifted_word H j j (LetterLiftAt j) (GapLetters X) (fun d hd => letterLiftAt_mem j d hd)
      (letterLiftAt_j j) u0 hu0 hS0
    rw [hst0, hfr] at this
    exact this
  · obtain ⟨u, hu, hS, hE⟩ := exists_word_minRankIdempotent_level_one_eq H j
    have hsurj := surjOn_wordOperator_level_one Mv Lr (GapLetters X) hbij (u.map (prj X j)) (fun d hd => by
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      exact (hS d' hd').1)
    set Lr' := Lr.comap (Mv.L 1).subtype
    have h1 : Module.finrank (PowerQuotientRing W0 (p : W0) 1) Lr' = 2 := by
      rw [← hfr, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) Lr'),
        Submodule.map_comap_subtype, inf_eq_right.2 hLr]
    have h2 : Lr' ≤ LinearMap.range (JointTargetComponent (MinRankIdempotent H j 1) j) := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := hsurj hy
      refine ⟨⟨x, hLr hx⟩, Subtype.ext ?_⟩
      rw [hE]
      exact hxy
    rw [← h1]
    exact Submodule.finrank_mono h2

theorem finrank_range_minRankIdempotent_of_ne [NeZero (qq X)] (j j' : Fin X.J) (hj : j' ≠ j) (hT : TgtV Mv) :
    letI : Field (PowerQuotientRing W0 (p : W0) 1) := H.hk0.toField
    Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (JointTargetComponent (MinRankIdempotent H j 1) j')) = 1 := by
  letI : Field (PowerQuotientRing W0 (p : W0) 1) := H.hk0.toField
  obtain ⟨⟨Lr, hLr, -, -, -, hnz, ⟨u1, hu1, hS1, hst1⟩, -⟩, -⟩ := hT
  haveI := (H.hv.1 1).2.1
  apply le_antisymm
  · have := range_targetComponent_lifted_word H j j' (LetterLiftOff j) (BackgroundLetterSet X) (fun d hd => letterLiftOff_mem j d hd)
      (letterLiftOff_o j j' hj) u1 hu1 hS1
    rw [hst1] at this
    exact this
  · obtain ⟨u, hu, hS, hE⟩ := exists_word_minRankIdempotent_level_one_eq H j
    obtain ⟨x, hx, hx0⟩ := hnz (u.map (prj X j')) (by simpa using hu) (fun d hd => by
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
      exact (hS d' hd').2 j' hj)
    have : (⟨JointTargetComponent (MinRankIdempotent H j 1) j' ⟨x, hLr hx⟩, ⟨_, rfl⟩⟩ :
        LinearMap.range (JointTargetComponent (MinRankIdempotent H j 1) j')) ≠ 0 := by
      intro h0
      apply hx0
      have := congrArg (fun v : LinearMap.range (JointTargetComponent (MinRankIdempotent H j 1) j') => ((v : Mv.L 1) : Mv.A 1)) h0
      simp only at this
      rw [hE] at this
      exact this
    exact Nat.one_le_iff_ne_zero.2 (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, this⟩).ne'

end

end Hzk
end G
end PadicSections
