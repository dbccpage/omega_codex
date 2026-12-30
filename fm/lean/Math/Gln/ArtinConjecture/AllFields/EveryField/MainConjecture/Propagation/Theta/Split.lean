import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Point
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Value
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzZero
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar wild)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B}
  {A R C : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [CommRing C] {V : Set (Pl 𝔫.K)} {U : OpenSubgroup T.LevelClassGroup}

open RankInduction₂
omit [Algebra ℤ_[p] R]
variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [Algebra (OO W) R] {𝔷 : OperatorMeasure 𝔫} {θ₁ : Sys F W} {𝔣 : Frame W n S} {θ : 𝔣.Ops 𝔫 → R} {r : ℕ}

variable {du : Bool}

variable (𝔷 θ₁ 𝔣 du) in
def Splits (κ : 𝔸 W (wildLev F).H) (𝔯 : Ideal R) (χ : Fin (n + 1) → F.G → R) (θ : 𝔣.Ops 𝔫 → R) : Prop :=
  ∀ (A : Type) [CommRing A] [IsCNL A] [IsArtinianRing A] [PComplete p A] (f : W →+* A) [IsLocalHom f] (z : R →+* OO A) (χ' : ℕ → Fin (n + 1) → F.G →* Aˣ) S',
    f.Finite → IsLocalHom z → 𝔯 ≤ RingHom.ker z → (∀ c, z (algebraMap _ _ (ultraLimitHom W c)) = ultraLimitHom A (f ∘ c)) → Stages S S' →
    (∀ᶠ m in NatHyperfilter, ∀ i, (S' m).Has (χ' m i) ∧ (∀ g, (χ' m i g).1 - 1 ∈ maximalIdeal A) ∧ ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → χ' m i g = 1) →
    (∀ i s h (h' : ∀ m, ofAbsGaloisRat p (s m) ∈ F.G), z (χ i ⟨ofSeq p s, h⟩) = ultraLimitHom A fun k => χ' k.2 i ⟨_, h' k.2⟩) →
    ∀ c, 𝔷.IsSeq S c → z (θ (𝔷.seq 𝔣 c)) = ultraLimitHom A fun k => (c k.2).of fun T =>
      glob (wildLev F) T (measureRingMap f κ) * ∏ i, tw (cond du (T.desc (χ' k.2 i))⁻¹ (T.desc (χ' k.2 i))) (measureRingMap f (θ₁ T))

theorem Eis.exists_value (h : Eis 𝔷 θ₁ du) (e : List Bool) (large : S.Large) (dp : S.IsDeep) {y : Sh.Datum (n + 1) (MvPowerSeries (Fin r) W) S} (sm : y.Small)
    (φ : ∀ j, Sh.TruncatedStageRing 𝔣.Λ j →ₐ[W] Sh.TruncatedStageRing (MvPowerSeries (Fin r) W) j) : ∃ (κ : _) (s : (ℕ → ThetaCoefficientIndex F) → Sh.StageRingProduct (Sh.TruncatedStageRing (MvPowerSeries (Fin r) W))), IsUnit κ ∧
    (∀ c, 𝔷.IsSeq S c → MainConjecturePropagation.HasValue 𝔫 (s c) n e y.st (𝔫.push S (R' := Sh.TruncatedStageRing (MvPowerSeries (Fin r) W)) (fun i => (φ i.1).toRingHom) (𝔷.seq 𝔣 c))) ∧
    ∀ (𝔯 : Ideal R) (g : OO (MvPowerSeries (Fin r) W) →+* R ⧸ 𝔯) (χ : Fin (n + 1) → F.G → R), IsLocalHom g →
      (∀ c : StageIndex₂ → W, g (ultraLimitHom _ (MvPowerSeries.C ∘ c)) = algebraMap _ _ (ultraLimitHom W c)) →
      (∀ i, ∀ w ∈ S, ∀ γ : F.G, ↑γ ∈ w.D → g (ultraLimitHom _ fun _ => (y.δ i (S.loc w γ)).1) = Ideal.Quotient.mk 𝔯 (χ i γ)) →
      (∀ c, 𝔷.IsSeq S c → Ideal.Quotient.mk 𝔯 (θ (𝔷.seq 𝔣 c)) = g (Sh.lim _ (s c))) → Splits 𝔷 θ₁ 𝔣 du κ 𝔯 χ θ := by
  have np (ι : Type) : ¬ IsUnit (p : MvPowerSeries ι W) := fun u => PComplete.mem_maximalIdeal p W (by simpa using u.map MvPowerSeries.constantCoeff)
  have ok := sm.ok dp (np _)
  have nil (j) : IsNilpotent (p : Sh.TruncatedStageRing 𝔣.Λ j) := ⟨j + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (I := maximalIdeal 𝔣.Λ) (np _) _)⟩
  obtain ⟨κ, un, H⟩ := h.value nil ok.ring (fun j => (φ j).toRingHom) n e y.st (𝔫.isChar ok) (𝔫.isNilpotent_chrs_sub_one ok)
  choose! m val rd using fun c (sq : 𝔷.IsSeq S c) => H (fun i => (c i.2).S) (fun i => (c i.2).U) (Pat.StageUltrafilter₃.snd (Filter.Eventually.and sq (KatzOperator.pic 𝔫 large.toFull)))
  refine ⟨κ, fun c i => cf (m c i) (c i.2).g (c i.2).k, un, fun c sq => val c sq (fun i => ⟨_, Submodule.subset_span ⟨((c i.2).g, (c i.2).k), rfl⟩⟩) _ (.of_forall fun _ => rfl), ?_⟩
  intro 𝔯 g χ lg gc gδ gθ C _ _ _ _ f _ z χ' S' _ lz le zc stg has zχ c sq
  obtain ⟨G, hG⟩ : ∃ G : (StageIndex₂ → MvPowerSeries (Fin r) W) →+* OO C, ∀ {s x}, g (ultraLimitHom _ s) = Ideal.Quotient.mk 𝔯 x → G s = z x :=
    ⟨((Ideal.Quotient.lift 𝔯 z le).comp g).comp (ultraLimitHom _), congrArg (Ideal.Quotient.lift 𝔯 z le)⟩
  obtain ⟨ζ, pt, eq⟩ := exists_pts f G (fun c => (hG (gc c)).trans (zc c)) fun l u => by
    obtain ⟨x, e⟩ := Ideal.Quotient.mk_surjective (g (ultraLimitHom _ fun _ => .X l))
    rw [hG e.symm] at u
    have : IsUnit (algebraMap _ (UltraRing (UltraRing (MvPowerSeries (Fin r) W))) (algebraMap (MvPowerSeries (Fin r) W) (UltraRing (MvPowerSeries (Fin r) W)) (.X l))) :=
      lg.1 (ultraLimitHom _ fun _ => .X l) (e ▸ (lz.1 _ u).map _)
    simpa using ((this.of_map _).of_map _).map MvPowerSeries.constantCoeff
  obtain ⟨N, bot⟩ := exists_nil C
  have kill {j} (l : N ≤ j) (i) : maximalIdeal _ ^ (j + 1) ≤ RingHom.ker (ζ i) := by
    have := pt_local (pt i).1 (pt i).2
    rw [RingHom.ker, ← bot, ← maximalIdeal_comap (ζ i)]
    exact (Ideal.pow_le_pow_right (by omega)).trans (Ideal.le_comap_pow _ N)
  have ex (k) := ae_extends (𝔫 := 𝔫) ok k ζ (kill le_rfl) (χ := (χ' · k)) (T := fun m => (c m).S) stg (Filter.Eventually.mono sq fun _ h => ⟨h.1.fixed, h.2⟩) (has.mono fun _ h => h k)
    fun w mem s d a b => lim_eq.1 ((eq _).symm.trans ((hG (gδ k w mem ⟨_, a⟩ d)).trans (zχ k s a b)))
  obtain ⟨s, hs⟩ := Sh.red_surjective (MvPowerSeries (Fin r) W) fun i => cf (m c i) (c i.2).g (c i.2).k
  rw [← hG (s := s) (by rw [gθ c sq, ← Sh.lim_red, hs]), eq, lim_eq]
  have late : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, N ≤ i.1 := Pat.eventually_stageUltrafilter_iff.2 (Nat.hyperfilter_le_atTop ((eventually_ge_atTop N).mono fun _ l => .of_forall fun _ => l))
  filter_upwards [rd c sq, eventually_all.2 ex, late] with i rd ex l
  let z : Sh.TruncatedStageRing (MvPowerSeries (Fin r) W) i.1 →+* C := Ideal.Quotient.lift _ (ζ i) (kill l i)
  have tower (w : Witt p) : algebraMap _ (Sh.TruncatedStageRing 𝔣.Λ i.1) w = algebraMap W _ (algebraMap _ W w) := congrArg (Ideal.Quotient.mk _) (IsScalarTower.algebraMap_apply (Witt p) W 𝔣.Λ w)
  exact (congrArg z (congrFun hs i)).trans (rd C f z _ (fun w => by rw [tower]; exact (congrArg z ((φ i.1).commutes (algebraMap _ W w))).trans ((pt i).1 _))
    (fun k => (ex k z fun _ => rfl).1) (fun k => (ex k z fun _ => rfl).2) _ _)

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
