import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrunwaldWang.PoitouTate
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.GrunwaldWangOddPrime
open ArtinSoluble ArtinSoluble.PoitouTate₃

variable {p : ℕ} [hp : Fact p.Prime]

theorem inv_neg {H : Subgroup GQ} {inv : InvMap GQ} (I : IsInv (ratCyclotomicCharacter p) H inv) {c : GQ → GQ → ZMod (p ^ 1)}
    (z : Z2 (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) H c) : inv _ (-c) = -inv _ c := by
  have := I.add (IsTorsionKilledByPow.zmod 1) z z.neg
  rw [add_neg_cancel, I.zero (IsTorsionKilledByPow.zmod 1)] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem cup_zero_left {Y : GQ → ZMod (p ^ 1)} :
    cupOneOne AddMonoidHom.mul (0 : GQ → ZMod (p ^ 1)) Y = 0 := by
  funext a b; simp [cupOneOne]

abbrev UnramifiedOutsideCocycles (p : ℕ) [Fact p.Prime] (U : Subgroup GQ) {ι : Type} (v : ι → QPlace) : AddSubgroup (U → ZMod (p ^ 1)) :=
  PoitouTate₃.GreenbergWiles₃.Z (PoitouTate₃.GreenbergWiles₃.fil U (InertiaOutsidePlaces U v)) (PoitouTate₃.GreenbergWiles₃.res U (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))))

open Classical in
def ext (U : Subgroup GQ) {ι : Type} (v : ι → QPlace) (y : UnramifiedOutsideCocycles p U v) : GQ → ZMod (p ^ 1) :=
  fun g => if hg : g ∈ U then y.1 ⟨g, hg⟩ else 0

section
variable {U : Subgroup GQ} {ι : Type} {v : ι → QPlace}

theorem ext_of_mem (y : UnramifiedOutsideCocycles p U v) {g : GQ} (hg : g ∈ U) : ext U v y g = y.1 ⟨g, hg⟩ := by
  unfold ext; rw [dif_pos hg]

theorem ext_add (y y' : UnramifiedOutsideCocycles p U v) : ext U v (y + y') = ext U v y + ext U v y' := by
  funext g
  by_cases hg : g ∈ U
  · rw [Pi.add_apply, ext_of_mem _ hg, ext_of_mem _ hg, ext_of_mem _ hg]; rfl
  · unfold ext; simp [hg]

theorem ext_z1 (hU : IsOpen (U : Set GQ)) (y : UnramifiedOutsideCocycles p U v) :
    Z1 (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) U (ext U v y) ∧ ∀ j ∈ InertiaOutsidePlaces U v, ext U v y j = 0 := by
  obtain ⟨hy1, hy2⟩ := y.2
  obtain ⟨⟨N, hN⟩, hJ⟩ := PoitouTate₃.GreenbergWiles₃.ev_fil.1 hy2
  obtain ⟨N', hN'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (N.isOpen.inter hU)
    ⟨N.one_mem, U.one_mem⟩
  refine ⟨⟨⟨N', fun a j hj => ?_⟩, fun a ha b hb => ?_⟩, fun j hj => ?_⟩
  · have hjU : j ∈ U := (hN' hj).2
    by_cases ha : a ∈ U
    · have haj := U.mul_mem ha hjU
      rw [ext_of_mem y haj, ext_of_mem y ha]
      have := hy1 ⟨a, ha⟩ ⟨j, hjU⟩
      rw [show (⟨a * j, haj⟩ : U) = ⟨a, ha⟩ * ⟨j, hjU⟩ from rfl, this, hN ⟨j, hjU⟩ (hN' hj).1, map_zero, add_zero]
    · have : a * j ∉ U := fun h => ha (by simpa using U.mul_mem h (U.inv_mem hjU))
      unfold ext; rw [dif_neg ha, dif_neg this]
  · rw [ext_of_mem y (U.mul_mem ha hb), ext_of_mem y ha, ext_of_mem y hb]
    exact hy1 ⟨a, ha⟩ ⟨b, hb⟩
  · rw [ext_of_mem y hj.1]; exact hJ ⟨j, hj.1⟩ hj
end

theorem solve {inv : Subgroup GQ → QPlace → InvMap GQ} (I : IsInvSystem p inv) {U : Subgroup GQ}
    (hU : IsOpen (U : Set GQ)) {ι : Type} [Fintype ι] {v : ι → QPlace} (hL : QLevel p U v)
    (T : ι → Prop) [DecidablePred T] (xT : ι → GQ → ZMod (p ^ 1)) (hxT : ∀ i, Z1 (triv p) ((v i).D ⊓ U) (xT i))
    (K : ∀ Y : GQ → ZMod (p ^ 1), Z1 (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) U Y → (∀ j ∈ InertiaOutsidePlaces U v, Y j = 0) →
      (∀ i, ¬ T i → OneCoboundary (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) ((v i).D ⊓ U) Y) → OneCoboundary (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) U Y) :
    ∃ h : GQ → ZMod (p ^ 1), Z1 (triv p) U h ∧ ∀ i, T i → ∀ a ∈ (v i).D ⊓ U, h a = xT i a := by
  classical
  have tS : Triv (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) (InertiaOutsidePlaces U v) := triv_of fun j hj => (PoitouTate₃.GreenbergWiles₃.out_eps hL.any j hj).2
  have : Finite (UnramifiedOutsideCocycles p U v) := PoitouTate₃.GreenbergWiles₃.finite_Z hU (PoitouTate₃.GreenbergWiles₃.mod_res (isDual U).right tS torsion_zmod_prime_pow_one_smul_eq_zero)
  have IL : ∀ i, IsInv (ratCyclotomicCharacter p) ((v i).D ⊓ U) (inv U (v i)) := fun i => (I.loc U hU (v i)).toIsInv
  have zY : ∀ (y : UnramifiedOutsideCocycles p U v) i, Z1 (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) ((v i).D ⊓ U) (ext U v y) :=
    fun y i => (ext_z1 hU y).1.mono inf_le_right
  let F : (ι → GQ → ZMod (p ^ 1)) → UnramifiedOutsideCocycles p U v → ZMod (p ^ 1) :=
    fun c y => ∑ i, inv U (v i) _ (cupOneOne AddMonoidHom.mul (c i) (ext U v y))
  have F_right : ∀ c : ι → GQ → ZMod (p ^ 1), (∀ i, Z1 (triv p) ((v i).D ⊓ U) (c i)) →
      ∀ y y', F c (y + y') = F c y + F c y' := fun c hc y y' => by
    simp only [F, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ext_add, cup_add_right]
    exact (IL i).add (IsTorsionKilledByPow.zmod 1) ((hc i).cup (zY y i) (isDual _).equiv) ((hc i).cup (zY y' i) (isDual _).equiv)
  have F_left : ∀ c c' : ι → GQ → ZMod (p ^ 1), (∀ i, Z1 (triv p) ((v i).D ⊓ U) (c i)) →
      (∀ i, Z1 (triv p) ((v i).D ⊓ U) (c' i)) → ∀ y,
      ∑ i, inv U (v i) _ (cupOneOne AddMonoidHom.mul (c i + c' i) (ext U v y)) = F c y + F c' y := fun c c' hc hc' y => by
    simp only [F, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cup_add_left]
    exact (IL i).add (IsTorsionKilledByPow.zmod 1) ((hc i).cup (zY y i) (isDual _).equiv) ((hc' i).cup (zY y i) (isDual _).equiv)
  let L : AddSubgroup (UnramifiedOutsideCocycles p U v →+ ZMod (p ^ 1)) :=
    { carrier := {l | ∃ c : ι → GQ → ZMod (p ^ 1), (∀ i, Z1 (triv p) ((v i).D ⊓ U) (c i)) ∧ (∀ i, T i → c i = 0) ∧
        ∀ y, l y = F c y}
      add_mem' := by
        rintro a b ⟨c, hc, hcT, hca⟩ ⟨c', hc', hcT', hcb⟩
        refine ⟨c + c', fun i => (hc i).add (hc' i), fun i hi => by simp [hcT i hi, hcT' i hi], fun y => ?_⟩
        rw [AddMonoidHom.add_apply, hca, hcb, ← F_left c c' hc hc' y]; rfl
      zero_mem' := ⟨0, fun _ => Z1.zero, fun _ _ => rfl, fun y => by
        simp only [F, AddMonoidHom.zero_apply, Pi.zero_apply, cup_zero_left]
        exact (Finset.sum_eq_zero fun i _ => (IL i).zero (IsTorsionKilledByPow.zmod 1)).symm⟩
      neg_mem' := by
        rintro a ⟨c, hc, hcT, hca⟩
        refine ⟨-c, fun i => (hc i).neg, fun i hi => by simp [hcT i hi], fun y => ?_⟩
        rw [AddMonoidHom.neg_apply, hca]
        simp only [F, Pi.neg_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e : cupOneOne AddMonoidHom.mul (-c i) (ext U v y) = -cupOneOne AddMonoidHom.mul (c i) (ext U v y) := by
          funext a b; simp [cupOneOne]
        rw [e, inv_neg (IL i) ((hc i).cup (zY y i) (isDual _).equiv)] }
  let xT' : ι → GQ → ZMod (p ^ 1) := fun i => if T i then xT i else 0
  have hxT' : ∀ i, Z1 (triv p) ((v i).D ⊓ U) (xT' i) := fun i => by
    by_cases h : T i
    · simp only [xT', if_pos h]; exact hxT i
    · simp only [xT', if_neg h]; exact Z1.zero
  let negΦ : UnramifiedOutsideCocycles p U v →+ ZMod (p ^ 1) := AddMonoidHom.mk' (fun y => -F xT' y) fun y y' => by
    rw [F_right xT' hxT' y y', neg_add]
  have hyp : ∀ y : UnramifiedOutsideCocycles p U v, (∀ l ∈ L, l y = 0) → negΦ y = 0 := by
    intro y hy
    have hR : ∀ i, ¬ T i → OneCoboundary (tw (ratCyclotomicCharacter p) (ZMod (p ^ 1))) ((v i).D ⊓ U) (ext U v y) := by
      intro i hi
      refine (I.loc U hU (v i)).one (isDual _).flip (zY y i) fun c hc => ?_
      let c1 : ι → GQ → ZMod (p ^ 1) := fun j => if j = i then c else 0
      have hc1 : ∀ j, Z1 (triv p) ((v j).D ⊓ U) (c1 j) := fun j => by
        by_cases h : j = i
        · subst h; simp only [c1, if_true]; exact hc
        · simp only [c1, if_neg h]; exact Z1.zero
      have l0 := hy (AddMonoidHom.mk' (F c1) (F_right c1 hc1))
        ⟨c1, hc1, fun j hj => by
          have : j ≠ i := fun e => hi (e ▸ hj)
          simp only [c1, if_neg this], fun _ => rfl⟩
      have e : F c1 y = inv U (v i) _ (cupOneOne AddMonoidHom.mul c (ext U v y)) := by
        simp only [F]
        rw [Finset.sum_eq_single i]
        · simp only [c1, if_true]
        · intro j _ hj
          simp only [c1, if_neg hj, cup_zero_left]
          exact (IL j).zero (IsTorsionKilledByPow.zmod 1)
        · intro h; exact (h (Finset.mem_univ i)).elim
      have z1 := (zY y i).cup hc (isDual ((v i).D ⊓ U)).flip.equiv
      have z2 := hc.cup (zY y i) (isDual ((v i).D ⊓ U)).equiv
      have bd := hc.cup_flip (zY y i) (isDual ((v i).D ⊓ U)).equiv
      have := (IL i).eq_of_bd (IsTorsionKilledByPow.zmod 1) z1 z2.neg (by rwa [sub_neg_eq_add])
      rw [this, inv_neg (IL i) z2, ← e]
      simpa using l0
    have hK := K (ext U v y) (ext_z1 hU y).1 (ext_z1 hU y).2 hR
    show -F xT' y = 0
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨m, hm⟩ := hK.mono (inf_le_right : (v i).D ⊓ U ≤ U)
    exact ((IL i).eq_zero (IsTorsionKilledByPow.zmod 1) ((hxT' i).cup (zY y i) (isDual _).equiv)).2 (bd2_cup (hxT' i) m hm)
  obtain ⟨c, hc, hcT, hcF⟩ := Aux.AuxiliaryPrimeExistence₃.mem_of_ker_le L negΦ hyp
  obtain ⟨h, hz, -, hb⟩ := (I.glob hL).one (isDual U) (fun _ _ _ => rfl) (fun i => xT' i + c i)
    (fun i => (hxT' i).add (hc i)) (by
      intro h' z h0
      let y : UnramifiedOutsideCocycles p U v := ⟨PoitouTate₃.GreenbergWiles₃.res U h', PoitouTate₃.GreenbergWiles₃.res_mem (fun m => by rw [mu_apply, map_one, one_mul]) z h0⟩
      have agree : ∀ i, inv U (v i) _ (cupOneOne AddMonoidHom.mul (xT' i + c i) h') =
          inv U (v i) _ (cupOneOne AddMonoidHom.mul (xT' i + c i) (ext U v y)) := fun i =>
        (IL i).congr (IsTorsionKilledByPow.zmod 1) (((hxT' i).add (hc i)).cup (z.mono inf_le_right) (isDual _).equiv)
          (((hxT' i).add (hc i)).cup (zY y i) (isDual _).equiv) fun a ha b hb => by
            simp only [cupOneOne]
            rw [ext_of_mem y (U.mul_mem ha.2 hb.2), ext_of_mem y ha.2]
      rw [Finset.sum_congr rfl fun i _ => agree i, F_left xT' c hxT' hc y, ← hcF y]
      show F xT' y + -F xT' y = 0
      exact add_neg_cancel _)
  refine ⟨h, hz, fun i hi a ha => ?_⟩
  have := bd_triv.1 (hb i) a ha
  simp only [xT', if_pos hi, hcT i hi, add_zero, Pi.sub_apply] at this
  exact sub_eq_zero.1 this

end ArtinAllFieldsProofs.GrunwaldWangOddPrime
