import Gln.ArtinConjecture.AllFields.CharacterSpaces.NaturalFunctions
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Universal
noncomputable section
namespace ArtinAllFields.Fld.Lev.BoundedMeasures
open AdicCompletionLimits
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O B R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing B] [CommRing R] [CommRing R'] {𝔰 : Ideal (S.𝔸 O N)} (θ : S.BoundedMeasures 𝔰)

theorem over_iwasawa {x : Pt O (S.Tor N) R} (h : S.Over 𝔰 x) (Δ : Type) [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] :
    S.Over 𝔰 (x.map (algebraMap R (Iwasawa R Δ))) :=
  ⟨by rw [ideal_map]; exact AdicCompletionLimits.complete_iwasawa (.map (IsNoetherian.noetherian _) x) h.1, fun a ha => (h.2 a ha).map (algebraMap R _)⟩

theorem map_germ {x : Pt O (S.Tor N) R} {g : R →+* R'} (h : S.Over 𝔰 x) (h' : S.Over 𝔰 (x.map g)) :
    θ.val T ((x.map g).germ T.LevelClassGroup) = mapCoeff _ g (θ.val T (x.germ T.LevelClassGroup)) := by
  rw [Pt.germ_map, θ.val_map]
  · rw [Pt.germ_fst]; exact over_iwasawa h _
  · rw [← Pt.germ_map, Pt.germ_fst]; exact over_iwasawa h' _

theorem divTw_eq (a : S.Tor N × T.LevelClassGroup) : S.divTw T N a = (T.trunc N (S.toTor T N le_rfl a.1) * (T.glob (Fin.last N) a.2)⁻¹, a.2) := rfl

theorem fst_germ_divTw (x : Pt O (T.Tor (N + 1)) R) :
    ((x.germ T.LevelClassGroup).pull (S.divTw T N)).fst = ((x.pull (T.trunc N)).pull (S.toTor T N le_rfl)).map (algebraMap R _) := by
  rw [← Pt.map_pull, ← Pt.map_pull, ← Pt.germ_fst]
  simp only [Pt.fst, Pt.pull_pull]
  refine congrArg _ (ContinuousMonoidHom.ext fun a => (divTw_eq (a, 1)).trans ?_)
  rw [map_one, inv_one, mul_one]; rfl

theorem over_germ_divTw {x : Pt O (T.Tor (N + 1)) R} (h : S.Over 𝔰 ((x.pull (T.trunc N)).pull (S.toTor T N le_rfl))) :
    S.Over 𝔰 ((x.germ T.LevelClassGroup).pull (S.divTw T N)).fst := by rw [fst_germ_divTw]; exact over_iwasawa h _

theorem map_L_level {x : Pt O (T.Tor (N + 1)) R} {g : R →+* R'} (h : S.Over 𝔰 ((x.pull (T.trunc N)).pull (S.toTor T N le_rfl)))
    (h' : S.Over 𝔰 (((x.map g).pull (T.trunc N)).pull (S.toTor T N le_rfl))) : θ.L (x.map g) = mapCoeff _ g (θ.L x) := by
  have := over_germ_divTw h'
  unfold L
  rw [Pt.germ_map, Pt.map_pull] at this ⊢
  exact θ.val_map _ _ _ (over_germ_divTw h) this

theorem map_L [IsLocalRing R] [IsLocalRing R'] {x : Pt O (S.Tor (N + 1)) R} {g : R →+* R'} (h : S.Near x) (h' : S.Near (x.map g))
    (le : (x.pull (S.trunc N)).centre ≤ 𝔰) : θ.L (x.map g) = mapCoeff _ g (θ.L x) := by
  refine θ.map_L_level ?_ ?_ <;> rw [toTor_self, Pt.pull_id]
  exacts [over_of_near h.trunc le, over_of_near h'.trunc (((x.pull _).centre_map_le g).trans le)]

section
variable [𝔰.IsPrime]

theorem isNat (T : F.Lev) : IsNat (S.eis O N) 𝔰.primeCompl fun _ _ y => θ.val T y :=
  fun _ _ _ _ y g h h' => θ.val_map T y g (over_iff.2 h) (over_iff.2 h')

def ofNat (f : ∀ (T : F.Lev) (R : Type) [CommRing R], Pt O (S.Tor N × T.LevelClassGroup) R → R) (hf : ∀ T, IsNat (S.eis O N) 𝔰.primeCompl (f T)) : S.BoundedMeasures 𝔰 :=
  ⟨fun T R _ => f T R, fun T _ _ _ _ y g h h' => hf T y g (over_iff.1 h) (over_iff.1 h')⟩

variable (𝔰) in
theorem exists_pair (T : F.Lev) : ∃ (C : Type) (_ : CommRing C) (v : Pt O (S.Tor N × T.LevelClassGroup) C), IsPair (S.eis O N) 𝔰.primeCompl v ∧ S.Over 𝔰 v.fst ∧
    ∀ (R : Type) [CommRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R), S.Over 𝔰 y.fst → ∃ g : C →+* R, y = v.map g := by
  obtain ⟨C, _, v, h⟩ : ∃ (C : Type) (_ : CommRing C) (v : Pt O (S.Tor N × T.LevelClassGroup) C), IsPair (S.eis O N) 𝔰.primeCompl v := exists_isLocalisedAdicCompletion _ _
  exact ⟨C, _, v, h, over_iff.2 (over_map_push_iff.1 h.toOv), fun R _ y hy => h.lift (over_map_push_iff.2 (over_iff.1 hy))⟩

theorem exists_of_pair {C : F.Lev → Type} [∀ T, CommRing (C T)] {v : ∀ T : F.Lev, Pt O (S.Tor N × T.LevelClassGroup) (C T)}
    (h : ∀ T, IsPair (S.eis O N) 𝔰.primeCompl (v T)) (c : ∀ T, C T) : ∃ θ : S.BoundedMeasures 𝔰, ∀ T, θ.val T (v T) = c T := by
  choose f hf e using fun T => exists_isNat (h T) (c T)
  exact ⟨ofNat f hf, e⟩

theorem exists_of_nil {V : ∀ (T : F.Lev) (R : Type) [CommRing R], Pt O (S.Tor N × T.LevelClassGroup) R → R → Prop}
    (h : ∀ T, IsValues (S.eis O N) 𝔰.primeCompl (V T)) : ∃ θ : S.BoundedMeasures 𝔰,
    ∀ (T : F.Lev) (R : Type) [CommRing R] [IsNoetherianRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R), IsNilpotentOnAndInverts (S.eis O N) 𝔰.primeCompl y.fst → V T R y (θ.val T y) := by
  choose f hf e using fun T => (h T).exists_isNat
  exact ⟨ofNat f hf, e⟩
end

theorem val_eq_of_germ (θ' : S.BoundedMeasures 𝔰) (h𝔰 : S.IsSeedPt 𝔰)
    (H : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (x : Pt O (S.Tor N) C), x.centre = 𝔰 → θ.val T (x.germ T.LevelClassGroup) = θ'.val T (x.germ T.LevelClassGroup))
    {y : Pt O (S.Tor N × T.LevelClassGroup) R} (hy : S.Over 𝔰 y.fst) : θ.val T y = θ'.val T y := by
  obtain ⟨B, _, _, _, u, hu, rfl⟩ := exists_univ h𝔰
  obtain ⟨g, e⟩ := hu.lift hy
  have nat : IsNat (S.eis O N) u.centre.primeCompl fun _ _ y => θ.val T y - θ'.val T y := fun _ _ _ _ y g h h' =>
    (congrArg₂ (· - ·) (θ.isNat T y g h h') (θ'.isNat T y g h h')).trans (map_sub g _ _).symm
  have := nat.mem_of_germ hu.isAdicCompletion (J := ⊥) (fun C _ _ _ q _ _ => sub_eq_zero.2 (H C _ (u.centre_map q))) (over_iff.1 hy) e
  rwa [Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at this

end ArtinAllFields.Fld.Lev.BoundedMeasures
