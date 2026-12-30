import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.DualCocycleCoboundary
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃ ArtinGaloisProofs.TamePoitouTateOrthogonality

theorem ArtinGalois.Newton.tameReciprocityPartOfInvariants_holds : ArtinGalois.Newton.TameReciprocityPartOfInvariants := by
  unfold ArtinGalois.Newton.TameReciprocityPartOfInvariants ArtinGalois.Newton.PTb ArtinGalois.Newton.ForallTamePoitouTateData
  intro hI p _ m β F X _ _ a ι _ Q E hp2 hF hX ha1 hmul hac hQ hE hY V zp zq hV hzp hzq
  classical
  have := Fintype.ofFinite ι
  obtain ⟨inv, hsys, hglob⟩ := hI p hp2
  have hU : IsOpen ((Gal F : Subgroup GQ) : Set GQ) := isOpen_gal hF
  obtain ⟨κ, _, vp, hvc, hvi, hvo, hvV⟩ := exists_reps p F hF V hV
  have hq : ∀ i, (chosenPlace hQ i).ideal = Q.P i := fun _ => rfl
  set v : κ ⊕ ι → QPlace := Sum.elim vp (chosenPlace hQ) with hvdef
  have hv : ArtinGalois.Newton.NumberFieldLevel p (Gal F) v := isLevel_sumElim hF hQ vp hvc hvi hvo (chosenPlace hQ) hq
  have gd := hglob (Gal F) (κ ⊕ ι) v hv
  have d := isDual (m := m) hF hX ha1 hmul hac
  have t := triv_out ha1 hac hv
  have l : ∀ i, LocalDuality (ratCyclotomicCharacter p) ((v i).D ⊓ Gal F) (inv (Gal F) (v i)) := fun i => hsys.loc _ hU _
  have le : ∀ i, (v i).D ⊓ Gal F ≤ Gal F := fun _ => inf_le_right
  have ex_p : ∀ k, ∃ Z, ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) ((vp k).D ⊓ Gal F) Z ∧
      ((vp k).ideal ∈ V → ∀ g ∈ (vp k).D ⊓ Gal F, Z g = zp (vp k).ideal g) := by
    intro k
    by_cases hk : (vp k).ideal ∈ V
    · obtain ⟨Z, hZ, e⟩ := exists_ext_z1 hF (vp k) _ (hzp _ hk)
      exact ⟨Z, hZ, fun _ => e⟩
    · exact ⟨0, ArtinSoluble.PoitouTate₃.Z1.zero, fun h => absurd h hk⟩
  choose Zp hZp1 hZp2 using ex_p
  choose Zq hZq1 hZq2 using fun i => exists_ext_z1 hF (chosenPlace hQ i) (zq i) (hzq i)
  set base : κ ⊕ ι → GQ → X := Sum.elim Zp Zq with hbase_def
  have hbase : ∀ i, ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) ((v i).D ⊓ Gal F) (base i) := by
    rintro (k | i)
    exacts [hZp1 k, hZq1 i]
  have hx0 : ∀ i, ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) ((v i).D ⊓ Gal F) (β • base i) := fun i => z1_nsmul (hbase i) β
  set W : κ ⊕ ι → AddSubgroup (GQ → X) := Sum.elim (fun _ => ⊥) (fun i => TameLocalCocycles (a := a) hQ i (E i)) with hW_def
  have hW : ∀ i, ∀ w ∈ W i, ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) ((v i).D ⊓ Gal F) w := by
    rintro (k | i) w hw
    · rw [show w = 0 from (AddSubgroup.mem_bot).1 hw]; exact ArtinSoluble.PoitouTate₃.Z1.zero
    · exact hw.1
  have : Finite (X →+ ZMod (p ^ m)) := DFunLike.finite _
  let T : (GQ → (X →+ ZMod (p ^ m))) →+ (ι → (X →+ ZMod (p ^ m)) × (X →+ ZMod (p ^ m))) :=
    AddMonoidHom.mk' (fun h i => (h (Q.φ i), h (Q.τ i))) fun _ _ => rfl
  have hT : ∀ h', ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) h' → (∀ j ∈ InertiaOutsidePlaces (Gal F) v, h' j = 0) → T h' = 0 →
      ∀ i, ∀ w ∈ W i, inv (Gal F) (v i) (ZMod (p ^ m)) (cupOneOne (pair p m X) w h') = 0 := by
    intro h' hh _ hT0 i w hw
    rcases i with k | i
    · have hw0 : w = 0 := (AddSubgroup.mem_bot).1 hw
      subst hw0
      exact ((l _).eq_zero d.tors ((ArtinSoluble.PoitouTate₃.Z1.zero).cup (hh.mono (le _)) (d.mono (le _)).equiv)).2
        (ArtinSoluble.PoitouTate₃.OneCoboundary.zero.cup_left (hh.mono (le _)) (d.mono (le _)).equiv)
    · have e := congrFun hT0 i
      simp only [T, AddMonoidHom.mk'_apply, Pi.zero_apply, Prod.mk_eq_zero] at e
      have hb : ArtinSoluble.PoitouTate₃.OneCoboundary (twistedDualAction p m (Gal F) a) ((v (.inr i)).D ⊓ Gal F) h' :=
        ⟨0, fun g hg => by simpa using vanish_loc hF hX ha1 hmul hac hQ i h' hh e.1 e.2 g hg⟩
      exact ((l _).eq_zero d.tors ((hW _ w hw).cup (hh.mono (le _)) (d.mono (le _)).equiv)).2
        (hb.cup_right (hW _ w hw) (hh.mono (le _)) (d.mono (le _)).equiv)
  have h0 : ∀ h', ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) h' → (∀ j ∈ InertiaOutsidePlaces (Gal F) v, h' j = 0) →
      (∀ i, ∀ w ∈ W i, inv (Gal F) (v i) (ZMod (p ^ m)) (cupOneOne (pair p m X) w h') = 0) →
      ∑ i, inv (Gal F) (v i) (ZMod (p ^ m)) (cupOneOne (pair p m X) (β • base i) h') = 0 := by
    intro h' hh hJ hperp
    have pq := fun i => perp_q hF hp2 hX ha1 hmul hac hQ i (E i) (hE i) (inv (Gal F) (v (.inr i))) (l (.inr i)) h' hh
      (hperp (.inr i))
    have hb := bd_of_hyp hF β hX ha1 hmul hac hQ E hY h' hh
      (fun P hP hp hS g hg => hJ g (mem_out hQ vp hvc (chosenPlace hQ) hq P hP (by
        rintro (h | ⟨i, h⟩)
        exacts [hp h, hS i h]) g hg))
      (fun i => (pq i).1) (fun i => (pq i).2)
    exact Finset.sum_eq_zero fun i _ => inv_smul_zero (l i) (le i) d β (hbase i) hh hb
  obtain ⟨x, hx, hxW, hsum⟩ := relax' l le d W hW T hT (fun i => β • base i) hx0 h0
  obtain ⟨h, hz, hJ, hb⟩ := gd.one d t x hx hsum
  refine ⟨h, fun g hg g' hg' => by rw [hz.2 g hg g' hg', ext1_of_mem hg], ?_, ?_, ?_⟩
  · refine unramifiedCochain_of_cocycle hF (Q.S p F) (auxiliarySet_smul_iff Q) (ext1 (Gal F) a) h hz.1 hz.2 fun P hP hS g hg => ?_
    exact hJ g (mem_out hQ vp hvc (chosenPlace hQ) hq P hP hS g hg)
  · intro P hP
    obtain ⟨k, rfl⟩ := hvV P hP
    obtain ⟨y, hy⟩ := hb (.inl k)
    have e0 : x (.inl k) = β • Zp k := by
      have := hxW (.inl k)
      simpa [W, base, sub_eq_zero] using this
    refine ⟨y, fun g hg => ?_⟩
    have hg' : g ∈ (vp k).D ⊓ Gal F := by rw [QPlace.D_eq]; exact hg
    have := hy g hg'
    simp only [Pi.sub_apply, e0, Pi.smul_apply] at this
    rw [hZp2 k hP g hg', ext1_of_mem hg'.2] at this
    exact this
  · intro i
    obtain ⟨y, hy⟩ := hb (.inr i)
    have hτ := (hQ.tame i).1
    have hτD : Q.τ i ∈ (v (.inr i)).D ⊓ Gal F := ⟨by rw [QPlace.D_eq]; exact Ine_le_Dec _ hτ.1, hτ.2⟩
    have h1 := hy _ hτD
    rw [action_trivial_on_inertia hac ha1 (Q.P i) (hQ.max i).1 (hQ.max i).2 _ hτ y, sub_self] at h1
    have h2 := (hxW (.inr i)).2
    have h3 := hZq2 i _ hτD
    simp only [Pi.sub_apply, Pi.smul_apply, base, Sum.elim_inr] at h1 h2
    rw [← h3]
    have : h (Q.τ i) - β • Zq i (Q.τ i) = (h (Q.τ i) - x (.inr i) (Q.τ i)) + (x (.inr i) (Q.τ i) - β • Zq i (Q.τ i)) := by abel
    rw [this, h1, zero_add]
    exact h2
