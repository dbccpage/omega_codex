import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.AuxiliaryFields
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.GoodPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist.CharacterLists
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory Filter Function
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fam.IsIso D.B] (P : Mod.Point V 𝔏 ι) {Q : Finset D.Probe} {T : SliceModulus D}
  (s : (G.Can.BundledLayer.K D.toR).Splits Q)

theorem eventually_gives (Q) {N : D.Layer} (sf : N.Safe) : ∀ᶠ T : SliceModulus D in atTop, Gives T Q N.U := by
  have big {S : Set (Place p)} (fin : (Place.char '' S).Finite) : ∀ᶠ T : SliceModulus D in atTop, ∀ w ∈ S, D.Good w → w ∈ T.S := by
    let U := {w | w.char ∈ Place.char '' S ∧ D.Good w}
    have st {g w} (hg : g ∈ D.F) : w ∈ U → g • w ∈ U := .imp (by simp) (D.good_smul hg).2
    have R := D.isGoodModulus_basePlaces
    exact (eventually_ge_atTop (α := SliceModulus D) ⟨⟨D.pR ∪ U, R.toIsLevel.union ⟨fun g h _ => st (D.K_le_F h), fin.subset (Set.image_subset_iff.2 fun _ h => h.1)⟩⟩,
      fun _ h => .inl (.inr h), fun w => Or.imp (D.conjStable_basePlaces w) (st D.c_mem_F), fun w h n => h.elim (R.good w · n) (·.2)⟩).mono
      fun T le w m g => le (.inr ⟨⟨w, m, rfl⟩, g⟩)
  have one (L : LimitField p) : ∀ᶠ T : SliceModulus D in atTop, L ≤ D.K → ArtinSoluble.Aux.Onto L.toSubgroup ℤ_[p] (pPlaces p ∪ R.Setting.primesUnderProbes Q) T.S :=
      eventually_imp_distrib_left.2 fun le => by
    have hT := (isLevel_pPlaces L.toSubgroup).union ((D.isPrimeSet_primesUnderProbes Q).mono (le.trans D.setting_le_conjugationFixedField))
    obtain ⟨A, aux, -, onto⟩ := ArtinSoluble.Aux.exists_onto (𝒜 := {g | D.IsNontrivialInGamma g}) D.p_ne_two (D.K_complex.mono le) hT (.of_dense fun g h => mem_closure_iff.2 fun s o m => by
      obtain ⟨U, hU⟩ := ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.exists_open_mul o m
      obtain ⟨x, a, -, c, d⟩ := D.exists_goodElt (le h.1) (U.1 ⊓ L)
      exact ⟨_, hU x a.1, d, Subgroup.mul_mem _ h ⟨a.2, c⟩⟩)
    refine (big aux.primeSet.finite).mono fun T h => onto.mono fun w m => h w m ?_
    obtain ⟨φ, hφ⟩ := w.exists_isFrob L
    obtain ⟨a, ⟨_, ne⟩, k, e⟩ := aux.cl_frob m hφ
    have eq {g} (h : g ∈ L) : D.classGroupToMinusQuotient (pPlaces p) (Cl.map le le_rfl (cl L (pPlaces p) g)) = D.toΓ ⟨g, le h⟩ := by
      rw [cl, dif_pos (by exact h)]; exact congr_arg D.toΓ (Subtype.ext (show 1 * g * 1⁻¹ = g by simp))
    exact ⟨(aux.isMoving m).not_mem_pPlaces, φ, hφ.mem_D, le hφ.mem, by rwa [← eq hφ.mem, e _ hT.2, eq k]⟩
  have := Purity₂.Gen.finite_above N.U.toSubgroup
  have : Finite {L // N.U ≤ L} := .of_injective (β := {M // N.U.toSubgroup ≤ M}) (fun L => ⟨L.1.toSubgroup, L.2⟩) fun _ _ e => Subtype.ext (OpenSubgroup.toSubgroup_injective (congrArg Subtype.val e))
  obtain ⟨U, l, u⟩ := LimitField.exists_level N.U
  filter_upwards [big l.finite, eventually_all.2 fun L : {L // N.U ≤ L} => one L] with T a b
  refine ⟨fun w n => ?_, fun L h => b ⟨L, h⟩⟩
  by_cases m : w ∈ U
  exacts [N.unram w (fun h => n (T.lv.level.2 h)) (mt (a w m) n), fun x h => u w m h.1]

variable {κ : Type} [Fintype κ] [DecidableEq κ] {L : LimitField p} {W : κ → PlaceAboveAuxiliaryPrime D} {π : κ → Q}

theorem isTame {N} (g : Gives T Q N) (l : N ≤ L) (le : L ≤ D.K) (o : Above D.K L (lnK Q) W π) {U : KuriharaNumbers.KuriharaLevel L}
    (e : U.S = T.S ∪ ⋃ i, (W i).w.prime L) : KuriharaNumbers.IsTame U fun i => (W i).mark L := by
  have deep i := (W i).isDeep_mark le (le_trans (g.unram _ ((W i).notMem T)) l)
  choose c c1 c2 _ using fun i => (deep i).exists_coords
  let δ (a k : κ ⊕ κ) : ℤ_[p] := (Pi.single a 1 : κ ⊕ κ → ℤ_[p]) k
  have lin (a b : ℤ_[p]) : ∃ f : Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p], ∀ z, f (.ofAdd z) = .ofAdd (a * z.1 + b * z.2) :=
    ⟨ArtinSoluble.Aux.mulHom (.coprod (.mulLeft a) (.mulLeft b)) (by fun_prop : Continuous fun z : _ × _ => a * z.1 + b * z.2), fun _ => rfl⟩
  choose lin hl using lin
  choose f f1 f2 f3 using fun k => (g.onto L l le).exists_char (fun i => ((W i).mark L).w) (fun i => .inr ⟨(W i).1, o.fst i ▸ (π i).2, _, (W i).2.2, rfl⟩)
    (fun i j g h e => o.upper i j ⟨g, h, e⟩) fun i => (lin (δ (.inl i) k) (δ (.inr i) k)).comp (c i)
  choose F hF using fun k => ArtinSoluble.Aux.exists_cl (S := U.S) (f k) fun w n => f3 k w (fun h => n (e.ge (.inl h))) fun i m => n (e.ge (.inr (Set.mem_iUnion.2 ⟨i, m⟩)))
  obtain ⟨E, hE⟩ := ArtinSoluble.Aux.exists_pi F
  refine ⟨E, fun w hw g m l => hE _ 0 fun k => (hF k g l).trans (f2 k w (.inl hw) (fun i => ?_) _ m), fun i => ⟨hE _ _ fun k => ?_, hE _ _ fun k => ?_⟩⟩
  · exact (System.disjoint_prime (T.lv.level.stable.mono le) ((W i).notMem T)).notMem_of_mem_left (T.lv.level.2 hw)
  · have m := (deep i).isTau.1
    rw [hF k _ m.2, f1 k i _ (Place.I_le_D _ m.1), ContinuousMonoidHom.comp_toFun, c1 i _ rfl, hl]; simp [δ]
  · have m := (deep i).isFrob
    rw [hF k _ m.1, f1 k i _ m.mem_D, ContinuousMonoidHom.comp_toFun, c2 i _ rfl, hl]; simp [δ]

end ArtinSoluble.L.Purity₂.Tr


