import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.TwistPoleCount
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.KernelIndex
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (supp)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem fd_12 (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') (hw : und C.le w = v) :
    fd C.le w = 1 ∨ fd C.le w = 2 := by
  obtain ⟨r, -, hidx, -⟩ := AutomorphicTensorProduct.idx_eq C Nat.prime_two v w hw
  have cm := AutomorphicTensorProduct.card_mul C Nat.prime_two v
  have c2 : (ov C.le v).card * (r * fd C.le w) = 2 := hidx ▸ cm
  have : fd C.le w ∣ 2 := ⟨r * (ov C.le v).card, c2.symm.trans (by ring)⟩
  exact (Nat.dvd_prime Nat.prime_two).1 this
theorem sat_cond (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {X : Isob k} {A1 : Isob k'} (wX : WBC C.le X A1)
    (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (sat1 : ∀ᶠ w in cofinite, satI A1 w = (t (und C.le w)).map (· ^ fd C.le w)) :
    ∀ᶠ v in cofinite, ((η.loc v (SymplecticTransfer.unif v) : ℂ) = 1 → satI X v = t v) ∧
      (satI X v).map (· ^ 2) = (t v).map (· ^ 2) := by
  have ev0 : ∀ᶠ w in cofinite, (satI X (und C.le w)).map (· ^ fd C.le w) = (t (und C.le w)).map (· ^ fd C.le w) :=
    (wX.and sat1).mono fun w h => h.1.symm.trans h.2
  have ev := (ev_ov' (h := C.le)).1 ev0
  filter_upwards [ev, LocalCoefficients.BaseChangeRankOne.unr_ae η] with v hv hu
  obtain ⟨w, hw⟩ := exists_placeUnder_eq₂ C.le v
  have E := hv w hw
  rw [hw] at E
  have oneOnPlaces : fd C.le w = 1 → satI X v = t v := fun h1 => by rw [h1] at E; simpa using E
  refine ⟨fun he => ?_, ?_⟩
  · have h1 : η.loc v = 1 := LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar.ext hu (fun _ _ => rfl) (Units.ext (by simpa using he))
    exact oneOnPlaces (fd_split hPl C Nat.prime_two hw ((AutomorphicTensorProduct.splitIn_iff C Nat.prime_two v).2 h1))
  · rcases fd_12 C v w hw with h | h
    · rw [oneOnPlaces h]
    · rw [h] at E; exact E
theorem exact_of (hS : UnitaryIsobaricStrongMultiplicityOne) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {Y : Isob k} {A2 : Isob k'}
    (uA2 : AutomorphicTensorProduct.Unit A2) (wY : WBC C.le Y A2) (hB : HasBaseChange C.le Y) {v : AutomorphicTensorProduct.Pl k} (hs : SplitIn C.le v)
    (Dv : Multiset (LocalHarmonicAnalysis.LinkedSegments.Cl (ptV k v)))
    (hD : ∀ w e, IsSplitCompletionIso (incl C.le) v w e → isobaricSupport A2 w = Dv.map (pull e.symm.toRingHom)) : isobaricSupport Y v = Dv := by
  obtain ⟨A', uA', w', ex'⟩ := hB
  obtain rfl := weakBaseChange_unique₄ hS C.le uA' uA2 w' wY
  obtain ⟨w, hw⟩ := exists_placeUnder_eq₂ C.le v
  obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn hPl C Nat.prime_two hw hs
  have e1 := ex' v w e he
  rw [hD w e he] at e1
  exact (Multiset.map_injective (pull_inj (x := ptV k v) (y := ptV k' w) e.symm)) e1.symm
theorem le_map2 {α β : Type} (M : Multiset α) (g f1 f2 : α → β) (hg : ∀ p, g p = f1 p ∨ g p = f2 p) :
    M.map g ≤ M.map f1 + M.map f2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]
    rcases hg p with e | e
    · rw [e]; exact (Multiset.cons_le_cons _ ih).trans (Multiset.le_cons_self _ _)
    · rw [e]; exact Multiset.cons_le_cons _ (ih.trans (Multiset.le_cons_self _ _))
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (supp)
variable {k : Fld} [NumberField k] {η1 η2 : Hecke k}
theorem isobaricTwist_eq_map_biquadraticTwistAction (X : Isob k) : twI η1 X = X.map (biquadraticTwistAction η1 η2 (1, 0)) := by
  refine Multiset.map_congr rfl fun x _ => ?_
  show cf (x.f.tw η1) x.2 = cf (x.f.tw (hk η1 η2 (1, 0))) x.2
  congr 2
  exact Hecke.ext' fun y => by rw [heckeCharProduct_val]; simp [show (1 : ZMod 2).val = 1 from rfl]
theorem isobaricSupport_biquadraticTwistAction_of_loc_eq_one (hG : Glob) (M : Multiset (CF k × G4)) (v : AutomorphicTensorProduct.Pl k) (h2v : η2.loc v = 1) :
    isobaricSupport (M.map fun p => biquadraticTwistAction η1 η2 (p.2.1, 0) p.1) v = isobaricSupport (M.map fun p => biquadraticTwistAction η1 η2 p.2 p.1) v := by
  unfold isobaricSupport; rw [Multiset.bind_map, Multiset.bind_map]
  refine Multiset.bind_congr fun p _ => ?_
  show supp (localComponentClass (p.1.f.tw (hk η1 η2 (p.2.1, 0))) v) = supp (localComponentClass (p.1.f.tw (hk η1 η2 p.2)) v)
  have gl := hG k p.1.rk p.1.f v p.1.2
  rw [(gl.2.2.2.2.2.2.2.1 _).1, (gl.2.2.2.2.2.2.2.1 _).1]
  have key : ∀ x, ((hk η1 η2 (p.2.1, 0)).loc v x : ℂ) = ((hk η1 η2 p.2).loc v x : ℂ) := fun x => by
    rw [heckeCharProduct_loc, heckeCharProduct_loc, h2v]; simp
  have e : lch (hk η1 η2 (p.2.1, 0)) v = lch (hk η1 η2 p.2) v := MonoidHom.ext fun x => Units.ext (key x)
  rw [e]
end BaseChangeAndInduction.TwistActionPoleCount
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct TwistActionPoleCount
theorem patchI (hPX : PoleOrderAtOneComparison) (hS : UnitaryIsobaricStrongMultiplicityOne) (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) : PatchI := by
  intro k _ G D t H
  obtain ⟨k1, _, s1, σ1, η1, C1, A1, F1, -, uA1, sat1, -⟩ := H ∅
  obtain ⟨X, uX, wX⟩ := F1.2.2.1 A1 uA1 (gal_stab hS hG hE C1 uA1 t sat1)
  have h1 := eta_pow hPl C1 Nat.prime_two
  have hX := sat_cond hPl C1 wX t sat1
  by_contra hno
  push Not at hno
  choose! f hfG hfD using hno
  obtain ⟨k2, _, s2, σ2, η2, C2, A2, F2, BC2, uA2, sat2, ex2⟩ :=
    H (((X + twI η1 X).powerset.toFinset).image f)
  obtain ⟨Y, uY, wY⟩ := F2.2.2.1 A2 uA2 (gal_stab hS hG hE C2 uA2 t sat2)
  have h2 := eta_pow hPl C2 Nat.prime_two
  have hY := sat_cond hPl C2 wY t sat2
  have hGs := Gs_twist_action_eq_of_satake h1 h2 hPX hG hE uX uY t hX hY
  obtain ⟨M, m1, m2⟩ := match_ (biquadraticTwistAction η1 η2) (fun x => biquadraticTwistAction_zero x) (biquadraticTwistAction_add h1 h2) X Y hGs
  have uZ : AutomorphicTensorProduct.Unit (M.map fun p => biquadraticTwistAction η1 η2 (p.2.1, 0) p.1) := fun π hπ => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hπ
    exact biquadraticTwistAction_unitary h1 h2 _ (uX _ (m1 ▸ Multiset.mem_map_of_mem Prod.fst hp))
  have hZ : (M.map fun p => biquadraticTwistAction η1 η2 (p.2.1, 0) p.1) ∈ (X + twI η1 X).powerset := by
    rw [Multiset.mem_powerset, isobaricTwist_eq_map_biquadraticTwistAction (η2 := η2), ← m1, Multiset.map_map]
    refine le_map2 M _ _ _ fun p => ?_
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) p.2.1 with h | h
    · left; rw [h]; exact biquadraticTwistAction_zero _
    · right; rw [h]; rfl
  obtain ⟨hs, hD⟩ := ex2 _ (Finset.mem_image.2 ⟨_, Multiset.mem_toFinset.2 hZ, rfl⟩) (hfG _ uZ)
  apply hfD _ uZ
  rw [isobaricSupport_biquadraticTwistAction_of_loc_eq_one hG M _ ((AutomorphicTensorProduct.splitIn_iff C2 Nat.prime_two _).1 hs), m2]
  exact exact_of hS hPl C2 uA2 wY (BC2 Y uY) hs _ hD
end BaseChangeAndInduction
end
end
