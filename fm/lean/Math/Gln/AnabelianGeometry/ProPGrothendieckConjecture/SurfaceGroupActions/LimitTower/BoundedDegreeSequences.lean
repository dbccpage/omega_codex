import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter AbsoluteGrothendieck Classical
open scoped IntermediateField
variable {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

def hasLevelDegreeLe (T : BranchedGaloisCover k Q) (N : OpenSubgroup Q) (D : ℕ) (f : T.KK) : Prop := f ∈ fx k T.af N ∧ dN k T.af N f ≤ D

section
variable (hK : DegreesAndPolesOnLevel k Q) (T : BranchedGaloisCover k Q)
include hK
theorem hasLevelDegreeLe_index_mul_of_le {N N' : OpenSubgroup Q} (h : N' ≤ N) {D : ℕ} {f : T.KK} (hf : hasLevelDegreeLe T N D f) :
    hasLevelDegreeLe T N' (N'.toSubgroup.index * D) f := by
  obtain ⟨n, hn⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 N N.isOpen).1
  refine ⟨(tower_mem_fixedField_iff T _ _).2 fun d hd => (tower_mem_fixedField_iff T _ _).1 hf.1 d (h hd), ?_⟩
  exact (((hK T.KK T.af N n T.lin hn).2.1 f hf.1).2 N' h).2.trans (Nat.mul_le_mul_left _ hf.2)

theorem hasLevelDegreeLe_of_le_of_mem_level {N N' : OpenSubgroup Q} (h : N' ≤ N) {D : ℕ} {f : T.KK} (hf : hasLevelDegreeLe T N' D f) (hN : f ∈ fx k T.af N) :
    hasLevelDegreeLe T N D f := by
  obtain ⟨n, hn⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 N N.isOpen).1
  exact ⟨hN, (((hK T.KK T.af N n T.lin hn).2.1 f hN).2 N' h).1.trans hf.2⟩

theorem hasLevelDegreeLe_add_and_mul {N : OpenSubgroup Q} {D D' : ℕ} {f f' : T.KK} (hf : hasLevelDegreeLe T N D f) (hf' : hasLevelDegreeLe T N D' f') :
    hasLevelDegreeLe T N (D + D') (f + f') ∧ hasLevelDegreeLe T N (D + D') (f * f') := by
  obtain ⟨n, hn⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 N N.isOpen).1
  have h := (hK T.KK T.af N n T.lin hn).1 f hf.1 f' hf'.1
  exact ⟨⟨add_mem hf.1 hf'.1, h.1.trans (add_le_add hf.2 hf'.2)⟩, mul_mem hf.1 hf'.1, h.2.trans (add_le_add hf.2 hf'.2)⟩

theorem hasLevelDegreeLe_algebraMap (N : OpenSubgroup Q) (c : k) : hasLevelDegreeLe T N 0 (algebraMap k _ c) := by
  obtain ⟨n, hn⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 N N.isOpen).1
  have h : algebraMap k T.KK c ∈ fx k T.af N := IntermediateField.algebraMap_mem _ c
  exact ⟨h, (((hK T.KK T.af N n T.lin hn).2.1 _ h).1.2 ⟨c, rfl⟩).le⟩
end

theorem hasLevelDegreeLe_inv (T : BranchedGaloisCover k Q) {N : OpenSubgroup Q} {D : ℕ} {f : T.KK} (hf : hasLevelDegreeLe T N D f) : hasLevelDegreeLe T N D f⁻¹ := by
  refine ⟨inv_mem hf.1, ?_⟩
  have h : k⟮f⁻¹⟯ = k⟮f⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self k f)))
    (IntermediateField.adjoin_simple_le_iff.2 (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k f⁻¹)))
  unfold dN
  rw [h]
  exact hf.2

theorem hasLevelDegreeLe_action (T : BranchedGaloisCover k Q) {N : OpenSubgroup Q} (hN : N.toSubgroup.Normal) {D : ℕ} {f : T.KK} (hf : hasLevelDegreeLe T N D f) (q : Q) :
    hasLevelDegreeLe T N D (T.af q f) := by
  have hm : ∀ (q : Q) z, z ∈ fx k T.af N → T.af q z ∈ fx k T.af N := fun q z hz => (tower_mem_fixedField_iff T _ _).2 fun d hd => by
    have h := (tower_mem_fixedField_iff T _ _).1 hz _ (hN.conj_mem d hd q⁻¹)
    calc T.af d (T.af q z) = T.af q (T.af (q⁻¹ * d * q⁻¹⁻¹) z) := by
          rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]; congr 2; group
      _ = _ := by rw [h]
  let e : T.KK →ₐ[k] T.KK := { (T.af q : T.KK →+* T.KK) with commutes' := fun c => T.lin.1 q c }
  have he : ∀ z, e z = T.af q z := fun _ => rfl
  have h1 : (fx k T.af N).map e = fx k T.af N := by
    ext z
    refine ⟨?_, fun hz => ⟨T.af q⁻¹ z, hm _ _ hz, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact hm q y hy
    · change T.af q _ = z
      rw [← RingAut.mul_apply, ← map_mul]; simp
  refine ⟨hm q f hf.1, ?_⟩
  have h2 := IntermediateField.relfinrank_map_map k⟮f⟯ (fx k T.af N) e
  rw [h1, IntermediateField.adjoin_map, Set.image_singleton, he] at h2
  exact h2.le.trans hf.2

theorem exists_normal_openSubgroup_le (N : OpenSubgroup Q) : ∃ M : OpenSubgroup Q, M.toSubgroup.Normal ∧ M ≤ N := by
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one N.isClopen N.one_mem
  exact ⟨H.toOpenSubgroup, H.isNormal', hH⟩

section
variable (hK : DegreesAndPolesOnLevel k Q) (U : Ultrafilter ℕ) (T : ℕ → BranchedGaloisCover k Q)
include hK
theorem hasLevelDegreeLe_add_mul {f f' : ∀ l, (T l).KK} (hf : ∃ N D, ∀ᶠ l in U, hasLevelDegreeLe (T l) N D (f l)) (hf' : ∃ N D, ∀ᶠ l in U, hasLevelDegreeLe (T l) N D (f' l)) :
    (∃ N D, ∀ᶠ l in U, hasLevelDegreeLe (T l) N D (f l + f' l)) ∧ ∃ N D, ∀ᶠ l in U, hasLevelDegreeLe (T l) N D (f l * f' l) := by
  obtain ⟨N, D, h⟩ := hf
  obtain ⟨N', D', h'⟩ := hf'
  have H := (h.and h').mono fun l hl => hasLevelDegreeLe_add_and_mul hK (T l) (hasLevelDegreeLe_index_mul_of_le hK (T l) (inf_le_left : N ⊓ N' ≤ N) hl.1)
    (hasLevelDegreeLe_index_mul_of_le hK (T l) (inf_le_right : N ⊓ N' ≤ N') hl.2)
  exact ⟨⟨_, _, H.mono fun l hl => hl.1⟩, _, _, H.mono fun l hl => hl.2⟩

theorem exists_eventually_hasLevelDegreeLe_algebraMap (c : ℕ → k) : ∃ N D, ∀ᶠ l in U, hasLevelDegreeLe (T l) N D (algebraMap k _ (c l)) :=
  ⟨⊤, 0, Eventually.of_forall fun l => hasLevelDegreeLe_algebraMap hK (T l) ⊤ (c l)⟩

def boundedSeqSubring : Subring (∀ l, (T l).KK) where
  carrier := {f | ∃ N D, ∀ᶠ l in U, hasLevelDegreeLe (T l) N D (f l)}
  mul_mem' ha hb := (hasLevelDegreeLe_add_mul hK U T ha hb).2
  add_mem' ha hb := (hasLevelDegreeLe_add_mul hK U T ha hb).1
  one_mem' := by simpa using exists_eventually_hasLevelDegreeLe_algebraMap hK U T 1
  zero_mem' := by simpa using exists_eventually_hasLevelDegreeLe_algebraMap hK U T 0
  neg_mem' {f} ha := by simpa using (hasLevelDegreeLe_add_mul hK U T (exists_eventually_hasLevelDegreeLe_algebraMap hK U T (-1)) ha).2

theorem mem_boundedSeqSubring_iff (f : ∀ l, (T l).KK) : f ∈ boundedSeqSubring hK U T ↔ ∃ N D, ∀ᶠ l in U, hasLevelDegreeLe (T l) N D (f l) := Iff.rfl

theorem action_mem_boundedSeqSubring (f : boundedSeqSubring hK U T) (q : Q) : (fun l => (T l).af q (f.1 l)) ∈ boundedSeqSubring hK U T := by
  obtain ⟨N, D, h⟩ := f.2
  obtain ⟨M, hM, hMN⟩ := exists_normal_openSubgroup_le N
  exact ⟨M, _, h.mono fun l hl => hasLevelDegreeLe_action (T l) hM (hasLevelDegreeLe_index_mul_of_le hK (T l) hMN hl) q⟩

theorem exists_field_quotient_boundedSeqSubring : ∃ (L : Type) (_ : Field L) (ν : boundedSeqSubring hK U T →+* L), Function.Surjective ν ∧ ∀ f, ν f = 0 ↔ ∀ᶠ l in U, f.1 l = 0 := by
  let I : Ideal (boundedSeqSubring hK U T) :=
    { carrier := {f | ∀ᶠ l in U, f.1 l = 0}
      add_mem' := fun {f f'} ha hb => (Eventually.and ha hb).mono fun l hl => by
        change f.1 l + f'.1 l = 0
        rw [hl.1, hl.2, add_zero]
      zero_mem' := Eventually.of_forall fun _ => rfl
      smul_mem' := fun c f ha => Eventually.mono ha fun l hl => by
        change c.1 l * f.1 l = 0
        rw [hl, mul_zero] }
  have hI : I.IsMaximal := by
    refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x hJ hx hxJ => ?_⟩
    · obtain ⟨l, hl⟩ := Eventually.exists (f := (U : Filter ℕ)) h
      exact one_ne_zero (α := (T l).KK) hl
    · obtain ⟨N, D, h⟩ := x.2
      let y : boundedSeqSubring hK U T := ⟨fun l => (x.1 l)⁻¹, N, D, h.mono fun l hl => hasLevelDegreeLe_inv (T l) hl⟩
      have h1 : 1 - y * x ∈ I := (Ultrafilter.eventually_not.2 hx).mono fun l hl => by
        change 1 - (x.1 l)⁻¹ * x.1 l = 0
        rw [inv_mul_cancel₀ hl, sub_self]
      simpa using J.add_mem (hJ h1) (J.mul_mem_left y hxJ)
  exact ⟨_, Ideal.Quotient.field I, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective, fun f => Ideal.Quotient.eq_zero_iff_mem⟩

def boundedSeqConst : (ℕ → k) →+* boundedSeqSubring hK U T :=
  (Pi.ringHom fun l => (algebraMap k (T l).KK).comp (Pi.evalRingHom (fun _ => k) l)).codRestrict _ fun c => exists_eventually_hasLevelDegreeLe_algebraMap hK U T c

def boundedSeqAction (q : Q) : boundedSeqSubring hK U T →+* boundedSeqSubring hK U T :=
  ((Pi.ringHom fun l => ((T l).af q : (T l).KK →+* (T l).KK).comp (Pi.evalRingHom (fun l => (T l).KK) l)).comp
    (boundedSeqSubring hK U T).subtype).codRestrict _ fun f => action_mem_boundedSeqSubring hK U T f q

theorem boundedSeqAction_apply (q : Q) (f : boundedSeqSubring hK U T) (l : ℕ) : (boundedSeqAction hK U T q f).1 l = (T l).af q (f.1 l) := rfl
end

theorem allBoundedDegreeSequences_of : allTowerSecondProperty → allBoundedDegreeSequences := fun h p _ k _ _ _ K _ _ _ Q _ _ _ _ _ _ g a b _ U μ T hμ hμ0 _ => by
  have hK := h k Q
  obtain ⟨L, _, ν, hs, h0⟩ := exists_field_quotient_boundedSeqSubring hK U T
  have heq : ∀ f f', ν f = ν f' ↔ ∀ᶠ l in U, f.1 l = f'.1 l := fun f f' => by
    rw [← sub_eq_zero, ← map_sub, h0]
    exact eventually_congr (Eventually.of_forall fun l => sub_eq_zero)
  obtain ⟨x, hx⟩ : ∃ x : K →+* L, ∀ c, x (μ c) = ν (boundedSeqConst hK U T c) :=
    ⟨μ.liftOfSurjective hμ ⟨ν.comp (boundedSeqConst hK U T), fun c hc => (h0 _).2 (((hμ0 c).1 hc).mono fun l hl => by
      change algebraMap k (T l).KK (c l) = 0
      rw [hl, map_zero])⟩, fun c => μ.liftOfSurjective_comp_apply hμ _ c⟩
  have hA : ∀ q, ∃ A : L →+* L, ∀ f, A (ν f) = ν (boundedSeqAction hK U T q f) := fun q =>
    ⟨ν.liftOfSurjective hs ⟨ν.comp (boundedSeqAction hK U T q), fun f hf => (h0 _).2 (((h0 f).1 hf).mono fun l hl => by
      rw [boundedSeqAction_apply, hl, map_zero])⟩, fun f => ν.liftOfSurjective_comp_apply hs _ f⟩
  choose A hA using hA
  have hm : ∀ q q' z, A (q * q') z = A q (A q' z) := fun q q' z => by
    obtain ⟨f, rfl⟩ := hs z
    rw [hA, hA, hA, heq]
    exact Eventually.of_forall fun l => by simp only [boundedSeqAction_apply, map_mul, RingAut.mul_apply]
  have h1 : ∀ z, A 1 z = z := fun z => by
    obtain ⟨f, rfl⟩ := hs z
    rw [hA, heq]
    exact Eventually.of_forall fun l => by simp only [boundedSeqAction_apply, map_one, RingAut.one_apply]
  obtain ⟨af, haf⟩ : ∃ af : Q →* RingAut L, ∀ q z, af q z = A q z :=
    ⟨{ toFun := fun q => RingEquiv.ofBijective (A q) ⟨(A q).injective, fun z => ⟨A q⁻¹ z, by rw [← hm, mul_inv_cancel, h1]⟩⟩
       map_one' := RingEquiv.ext h1
       map_mul' := fun q q' => RingEquiv.ext (hm q q') }, fun _ _ => rfl⟩
  have hfix : ∀ q f, af q (ν f) = ν f ↔ ∀ᶠ l in U, (T l).af q (f.1 l) = f.1 l := fun q f => by
    rw [haf, hA, heq]; rfl
  letI : Algebra K L := x.toAlgebra
  have hlin : ProfiniteSurfaceGroupLocal.Lin K af := by
    refine ⟨fun q c => ?_, fun z => ?_⟩
    · obtain ⟨c, rfl⟩ := hμ c
      change af q (x _) = x _
      rw [hx, hfix]
      exact Eventually.of_forall fun l => (T l).lin.1 q (c l)
    · obtain ⟨f, rfl⟩ := hs z
      obtain ⟨N, D, hN⟩ := f.2
      exact Subgroup.isOpen_mono (H₁ := N.toSubgroup) (H₂ := (MulAction.stabilizer (RingAut L) (ν f)).comap af)
        (fun d hd => (hfix d f).2 (hN.mono fun l hl => (tower_mem_fixedField_iff _ _ _).1 hl.1 d hd)) N.isOpen
  refine ⟨L, inferInstance, inferInstance, af, boundedSeqSubring hK U T, ν, hlin, fun _ => Iff.rfl, hs, h0, fun f c hc => ?_,
    fun f f' q hq => ?_, action_mem_boundedSeqSubring hK U T, fun f N => ?_⟩
  · change _ = x _
    rw [hx, heq]
    exact Eventually.of_forall hc
  · rw [haf, hA, heq]
    exact Eventually.of_forall hq
  · rw [mem_fixedField_iff_of_linear_action K Q L af hlin]
    refine ⟨fun hf => ?_, fun ⟨D, hD⟩ d hd => (hfix d f).2 (hD.mono fun l hl => (tower_mem_fixedField_iff _ _ _).1 hl.1 d hd)⟩
    obtain ⟨N0, D, hN⟩ := f.2
    let M : OpenSubgroup Q := N0 ⊓ N
    haveI : Finite (Q ⧸ M.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ M.isOpen
    have hall : ∀ᶠ l in U, ∀ c : Q ⧸ M.toSubgroup, c.out ∈ N.toSubgroup → (T l).af c.out (f.1 l) = f.1 l :=
      eventually_all.2 fun c => by
        by_cases hc : c.out ∈ N.toSubgroup
        · exact ((hfix _ f).1 (hf _ hc)).mono fun l hl _ => hl
        · exact Eventually.of_forall fun l h => absurd h hc
    refine ⟨_, (hN.and hall).mono fun l hl => hasLevelDegreeLe_of_le_of_mem_level hK (T l) (inf_le_right : M ≤ N)
      (hasLevelDegreeLe_index_mul_of_le hK (T l) (inf_le_left : M ≤ N0) hl.1) ((tower_mem_fixedField_iff _ _ _).2 fun d hd => ?_)⟩
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul M.toSubgroup d
    have h2 := hl.2 (d : Q ⧸ M.toSubgroup) (by rw [hm]; exact mul_mem hd m.2.2)
    rwa [hm, map_mul, RingAut.mul_apply, (tower_mem_fixedField_iff _ _ _).1 hl.1.1 m m.2.1] at h2
end ProPGrothendieck.SurfaceActionLimitTower.C
