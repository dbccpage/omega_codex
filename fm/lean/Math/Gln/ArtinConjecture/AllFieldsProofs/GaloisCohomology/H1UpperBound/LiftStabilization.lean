import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.LongExactSequence
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev zmodPowReduction₂ (a b : ℕ) (h : a ≤ b) : ZMod (p ^ b) →+* ZMod (p ^ a) := ZMod.castHom (pow_dvd_pow p h) _

theorem zmodPowReduction_comp (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) (x : ZMod (p ^ c)) :
    zmodPowReduction₂ a b h1 (zmodPowReduction₂ b c h2 x) = zmodPowReduction₂ a c (h1.trans h2) x :=
  DFunLike.congr_fun (RingHom.ext_zmod ((zmodPowReduction₂ a b h1).comp (zmodPowReduction₂ b c h2)) (zmodPowReduction₂ a c (h1.trans h2))) x

theorem zmodPowReduction_self (a : ℕ) (x : ZMod (p ^ a)) : zmodPowReduction₂ a a le_rfl x = x :=
  DFunLike.congr_fun (RingHom.ext_zmod (zmodPowReduction₂ (p := p) a a le_rfl) (RingHom.id _)) x

theorem zmodPowReduction_toZModPow (a b : ℕ) (h : a ≤ b) (r : ℤ_[p]) : zmodPowReduction₂ a b h (PadicInt.toZModPow b r) = PadicInt.toZModPow a r :=
  DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow a b h) r

variable {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

def rdV (a b : ℕ) (h : a ≤ b) (x : Fin m → ZMod (p ^ b)) : Fin m → ZMod (p ^ a) := fun i => zmodPowReduction₂ a b h (x i)

theorem vectorReduction_add (a b : ℕ) (h : a ≤ b) (x y : Fin m → ZMod (p ^ b)) : rdV a b h (x + y) = rdV a b h x + rdV a b h y :=
  funext fun i => map_add (zmodPowReduction₂ a b h) _ _

theorem vectorReduction_sub (a b : ℕ) (h : a ≤ b) (x y : Fin m → ZMod (p ^ b)) : rdV a b h (x - y) = rdV a b h x - rdV a b h y :=
  funext fun i => map_sub (zmodPowReduction₂ a b h) _ _

theorem vectorReduction_comp (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) (x : Fin m → ZMod (p ^ c)) :
    rdV a b h1 (rdV b c h2 x) = rdV a c (h1.trans h2) x := funext fun i => zmodPowReduction_comp a b c h1 h2 (x i)

theorem vectorReduction_surjective (a b : ℕ) (h : a ≤ b) : Function.Surjective (rdV (p := p) (m := m) a b h) := by
  intro y
  refine ⟨fun i => Function.surjInv (ZMod.ringHom_surjective (zmodPowReduction₂ (p := p) a b h)) (y i), funext fun i => ?_⟩
  exact Function.surjInv_eq (ZMod.ringHom_surjective (zmodPowReduction₂ (p := p) a b h)) (y i)

theorem vectorReduction_modPrimePowAction (a b : ℕ) (h : a ≤ b) (g : Γ p) (y : Fin m → ZMod (p ^ b)) :
    rdV a b h (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p b H R g y) = ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R g (rdV a b h y) := by
  unfold ArtinGalois.TateEulerIntegralRep.modPrimePowAction
  by_cases hg : g ∈ H
  · simp only [if_pos hg]
    funext i
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      rdV, map_sum, map_mul, zmodPowReduction_toZModPow]
  · simp [if_neg hg]

theorem oneCocycle_vectorReduction {a b : ℕ} (hab : a ≤ b) {h' : Γ p → Fin m → ZMod (p ^ b)}
    (hz : ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p b H R) H h') :
    ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R) H (fun g => rdV a b hab (h' g)) where
  sm := by
    obtain ⟨N, hN⟩ := hz.sm
    exact ⟨N, fun x n hn => by simp only [hN x n hn]⟩
  cyc x hx y hy := by
    simp only
    rw [hz.cyc x hx y hy, vectorReduction_add, vectorReduction_modPrimePowAction]

theorem oneCoboundary_vectorReduction_sub {a b : ℕ} (hab : a ≤ b) {x y : Γ p → Fin m → ZMod (p ^ b)}
    (h : ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p b H R) H (x - y)) :
    ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R) H ((fun g => rdV a b hab (x g)) - fun g => rdV a b hab (y g)) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨rdV a b hab u, fun g hg => ?_⟩
  have e := hu g hg
  simp only [Pi.sub_apply] at e ⊢
  rw [← vectorReduction_sub, e, vectorReduction_sub, vectorReduction_modPrimePowAction]

theorem smoothCochain_add {X : Type} [Add X] {f f' : Γ p → X} (hf : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 f) (hf' : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 f') :
    ArtinSoluble.PoitouTate₃.IsContinuousCochain1 (fun g => f g + f' g) := by
  obtain ⟨N1, h1⟩ := hf
  obtain ⟨N2, h2⟩ := hf'
  have hU : IsOpen ((N1 : Set (Γ p)) ∩ (N2 : Set (Γ p))) :=
    N1.toOpenSubgroup.isOpen.inter N2.toOpenSubgroup.isOpen
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    ⟨N1.toOpenSubgroup.one_mem, N2.toOpenSubgroup.one_mem⟩
  refine ⟨N, fun a n hn => ?_⟩
  obtain ⟨n1, n2⟩ := hN hn
  simp only [h1 a n n1, h2 a n n2]

theorem smoothCochain_ite_mem (hH : IsOpen (H : Set (Γ p))) {X : Type} [Zero X] {f : Γ p → X} (hf : ArtinSoluble.PoitouTate₃.IsContinuousCochain1 f) :
    ArtinSoluble.PoitouTate₃.IsContinuousCochain1 (fun g => if g ∈ H then f g else 0) := by
  obtain ⟨N1, h1⟩ := hf
  have hU : IsOpen ((H : Set (Γ p)) ∩ (N1 : Set (Γ p))) := hH.inter N1.toOpenSubgroup.isOpen
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    ⟨H.one_mem, N1.toOpenSubgroup.one_mem⟩
  refine ⟨N, fun a n hn => ?_⟩
  obtain ⟨nH, n1⟩ := hN hn
  by_cases ha : a ∈ H
  · simp only [if_pos (H.mul_mem ha nH), if_pos ha, h1 a n n1]
  · have han : a * n ∉ H := fun h => ha (by simpa using H.mul_mem h (H.inv_mem nH))
    simp only [if_neg ha, if_neg han]

theorem smoothCochain_coboundary (hI : ArtinGalois.TateEulerIntegralRep.IntRep p H R) (a : ℕ) (u : Fin m → ZMod (p ^ a)) :
    ArtinSoluble.PoitouTate₃.IsContinuousCochain1 (fun g => ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R g u - u) := by
  obtain ⟨N, hN⟩ := ArtinGaloisProofs.IntegralLimitGrowth.smooth_modPrimePowAction_of_intRep hI a
  exact ⟨N, fun x n hn => by simp only [hN x n hn]⟩

variable (H R) in
def Lifts (a b : ℕ) (hab : a ≤ b) (h : Γ p → Fin m → ZMod (p ^ a)) : Prop :=
  ∃ h', ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p b H R) H h' ∧
    ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R) H (h - fun g => rdV a b hab (h' g))

theorem lifts_mono {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {h : Γ p → Fin m → ZMod (p ^ a)}
    (hl : Lifts H R a c (hab.trans hbc) h) : Lifts H R a b hab h := by
  obtain ⟨h', hz, hb⟩ := hl
  refine ⟨fun g => rdV b c hbc (h' g), oneCocycle_vectorReduction hbc hz, ?_⟩
  simpa only [vectorReduction_comp] using hb

theorem lifts_congr {a b : ℕ} (hab : a ≤ b) {h1 h2 : Γ p → Fin m → ZMod (p ^ a)}
    (he : ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R) H (h1 - h2)) (hl : Lifts H R a b hab h2) : Lifts H R a b hab h1 := by
  obtain ⟨h', hz, hb⟩ := hl
  exact ⟨h', hz, oneCoboundary_sub_trans he hb⟩

theorem stab (hpos : ∀ n, 0 < ArtinGalois.TateEulerIntegralRep.h1 p n H R) (a : ℕ) :
    ∃ d, ∀ h, ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R) H h → Lifts H R a (a + d) (Nat.le_add_right a d) h →
      ∀ b (hab : a ≤ b), Lifts H R a b hab h := by
  let Q := Quot fun x y : {h | ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R) H h} =>
    ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R) H (x.1 - y.1)
  haveI : Finite Q := Nat.finite_of_card_ne_zero (hpos a).ne'
  let T : ℕ → Set Q := fun d => {q | ∃ x : {h | ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R) H h},
    Quot.mk _ x = q ∧ Lifts H R a (a + d) (Nat.le_add_right a d) x.1}
  have hT : ∀ d d', d ≤ d' → T d' ⊆ T d := fun d d' hd q ⟨x, hx, hl⟩ =>
    ⟨x, hx, lifts_mono (Nat.le_add_right a d) (Nat.add_le_add_left hd a) hl⟩
  have hex : ∃ n, ∃ d, (T d).ncard = n := ⟨_, 0, rfl⟩
  obtain ⟨d0, hd0⟩ := Nat.find_spec hex
  have hmin : ∀ d, Nat.find hex ≤ (T d).ncard := fun d => Nat.find_min' hex ⟨d, rfl⟩
  refine ⟨d0, fun h hz hl b hab => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rcases le_total d d0 with hd | hd
  · exact lifts_mono (Nat.le_add_right a d) (Nat.add_le_add_left hd a) hl
  · have heq : T d = T d0 := Set.eq_of_subset_of_ncard_le (hT d0 d hd) (by rw [hd0]; exact hmin d)
    have hmem : Quot.mk _ ⟨h, hz⟩ ∈ T d0 := ⟨⟨h, hz⟩, rfl, hl⟩
    rw [← heq] at hmem
    obtain ⟨x, hx, hxl⟩ := hmem
    exact lifts_congr _ (quot_eq_iff.1 hx.symm) hxl

variable (H R) in
def LiftsToEveryLevel (a : ℕ) (h : Γ p → Fin m → ZMod (p ^ a)) : Prop :=
  ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R) H h ∧ ∀ b (hab : a ≤ b), Lifts H R a b hab h

theorem step (hI : ArtinGalois.TateEulerIntegralRep.IntRep p H R) (hpos : ∀ n, 0 < ArtinGalois.TateEulerIntegralRep.h1 p n H R) {a : ℕ}
    {h : Γ p → Fin m → ZMod (p ^ a)} (hs : LiftsToEveryLevel H R a h) :
    ∃ h', LiftsToEveryLevel H R (a + 1) h' ∧ ∀ g ∈ H, rdV a (a + 1) (Nat.le_succ a) (h' g) = h g := by
  obtain ⟨d, hd⟩ := stab hpos (a + 1)
  have hab : a ≤ a + 1 + d := by omega
  obtain ⟨h2, hz2, hb2⟩ := hs.2 (a + 1 + d) hab
  let h1 : Γ p → Fin m → ZMod (p ^ (a + 1)) := fun g => rdV (a + 1) (a + 1 + d) (Nat.le_add_right _ _) (h2 g)
  have hz1 : ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (a + 1) H R) H h1 := oneCocycle_vectorReduction _ hz2
  have hs1 : LiftsToEveryLevel H R (a + 1) h1 := ⟨hz1, hd h1 hz1 ⟨h2, hz2, oneCoboundary_sub_refl _⟩⟩
  have hb1 : ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p a H R) H (h - fun g => rdV a (a + 1) (Nat.le_succ a) (h1 g)) := by
    simpa only [h1, vectorReduction_comp] using hb2
  obtain ⟨ub, hub⟩ := hb1
  obtain ⟨u, rfl⟩ := vectorReduction_surjective (p := p) (m := m) a (a + 1) (Nat.le_succ a) ub
  let h' : Γ p → Fin m → ZMod (p ^ (a + 1)) := fun g => h1 g + (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (a + 1) H R g u - u)
  have hz' : ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (a + 1) H R) H h' := by
    refine ⟨smoothCochain_add hz1.sm (smoothCochain_coboundary hI (a + 1) u), fun x hx y hy => ?_⟩
    simp only [h', hz1.cyc x hx y hy, (ArtinGaloisProofs.IntegralLimitGrowth.isAct_modPrimePowAction_of_intRep hI (a + 1)).mul x hx y hy u, map_add, map_sub]
    abel
  have hbb : ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p (a + 1) H R) H (h' - h1) :=
    ⟨u, fun g hg => by simp only [h', Pi.sub_apply]; abel⟩
  refine ⟨h', ⟨hz', fun b hb => lifts_congr hb hbb (hs1.2 b hb)⟩, fun g hg => ?_⟩
  have e := hub g hg
  simp only [Pi.sub_apply] at e
  simp only [h', vectorReduction_add, vectorReduction_sub, vectorReduction_modPrimePowAction]
  rw [← e]; abel

end
end ArtinGaloisProofs.TorsionH1UpperBound
