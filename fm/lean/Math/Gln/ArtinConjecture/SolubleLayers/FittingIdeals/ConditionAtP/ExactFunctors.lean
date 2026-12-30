import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.GlobalArgument
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.FunctorialSplitting
namespace ArtinSoluble.R.Local
open DiscreteCohomology Setting Lift Function
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.Tower} {Pb : Set (Place p)} {C : Type} [CommRing C]
  {𝔫 : Ideal C} {V M : Fn C}

theorem exists_mem_eps (T : D.Tower) (n : ℕ) :
    ∃ L, T.Mem L ∧ ∀ g ∈ L.U, PadicInt.toZModPow n (eps p g : ℤ_[p]) = 1 := by
  obtain ⟨B, hB, -⟩ := T.exists_bot
  let f : 𝔾 p →* ZMod (p ^ n) := (PadicInt.toZModPow n).toMonoidHom.comp ((Units.coeHom _).comp (eps p).toMonoidHom)
  have hf : ∀ g, g ∈ f.ker ↔ PadicInt.toZModPow n (eps p g : ℤ_[p]) = 1 := fun _ => .rfl
  have ho : IsOpen (f.ker : Set (𝔾 p)) := by
    convert (isOpen_dvd (NeZero.ne ((p : ℤ_[p]) ^ n))).preimage (f := fun g => (eps p g : ℤ_[p]) - 1)
      ((Units.continuous_val.comp (eps p).continuous).sub continuous_const)
    ext g
    refine (hf g).trans (Iff.trans ?_ toZModPow_eq_zero)
    rw [map_sub, map_one, sub_eq_zero]
  obtain ⟨L, o, h⟩ := hB.exists_over ⟨f.ker, ho⟩ (fun g hg => (hf g).2 (by simp [D.eps_N hg]))
    fun w hw g hg => (hf g).2 (by simp [Place.eps_eq_one_of_mem_I hw hg.1])
  exact ⟨L, o.mem, h⟩

structure Retractions (Pb : Set (Place p)) (𝔫 J : Ideal C) (AV : Act D.K.toSubgroup V) (AM : Act D.K.toSubgroup M)
    (α : V.Hom M) where
  r (E : Type) [AddCommGroup E] [Module C E] : Place p → M.obj E →ₗ[C] V.obj E
  retract {E : Type} [AddCommGroup E] [Module C E] : Kills J E → ∀ v ∈ Pb, ∀ x, r E v (α.app E x) = x
  equiv {E : Type} [AddCommGroup E] [Module C E] : Kills J E → ∀ v ∈ Pb, ∀ (g : D.GK) m,
    r E ((g : 𝔾 p) • v) (AM.ρ E g m) = AV.ρ E g (r E v m)
  nat {E E' : Type} [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E'] : Kills J E → Kills J E' →
    ∀ v ∈ Pb, ∀ (f : E →ₗ[C] E') m, r E' v (M.map f m) = V.map f (r E v m)
  inj (m) : (∀ v ∈ Pb, r (C ⧸ 𝔫) v m = 0) → m = 0

theorem Core.retractions {AV : Act D.K.toSubgroup V} {AM : Act D.K.toSubgroup M} {α : V.Hom M}
    {B : D.Layer} (c : Core T B Pb (AV.ρ (C ⧸ 𝔫)) (AM.ρ (C ⧸ 𝔫)) (α.app _)) (hPb : Pb ⊆ pPlaces p) (st : IsStable D.K Pb)
    (hp : (p : C) ∈ 𝔫) {n : ℕ} (hn : n ≠ 0) (hV : V.IsExact (𝔫 ^ n) 𝔫) (hM : M.IsExact (𝔫 ^ n) 𝔫)
    (hα : ∀ (E : Type) [AddCommGroup E] [Module C E] g x, α.app E (AV.ρ E g x) = AM.ρ E g (α.app E x))
    (inj : ∀ (E : Type) [AddCommGroup E] [Module C E], Kills (𝔫 ^ n) E → Injective (α.app E))
    (sm : ∀ (E : Type) [AddCommGroup E] [Module C E] x, ∃ L : D.Layer, x ∈ Z0 (AM.ρ E) L.U)
    (htriv : ∃ L : D.Layer, ∀ (E : Type) [AddCommGroup E] [Module C E], Kills (𝔫 ^ n) E → TrivialOn (AV.ρ E) L.U) :
    Nonempty (Retractions Pb 𝔫 (𝔫 ^ n) AV AM α) := by
  obtain ⟨L₁, h₁⟩ := htriv
  obtain ⟨L₂, -, h₂⟩ := exists_mem_eps T n
  have hG : ∀ L : D.Layer, IsGalPExt p D.Kω.toSubgroup L.U := fun L => Layer.isGalPExt (le_top (a := L))
  have hJ := Ideal.pow_le_self (I := 𝔫) hn
  have : ∀ (E : Type) [AddCommGroup E] [Module C E] (v : Place p), ∃ r : M.obj E →ₗ[C] V.obj E, Kills (𝔫 ^ n) E → v ∈ Pb →
      ∀ m x, r m = x ↔ m - α.app E x ∈ aug (AM.ρ E) (v.D ⊓ B.U ⊓ (L₁ ⊓ L₂).U) := by
    intro E _ _ v
    by_cases h : Kills (𝔫 ^ n) E ∧ v ∈ Pb
    swap; exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
    have H := isCompl_aug hα (q := p ^ n) (D := v.D ⊓ B.U) le_rfl hJ hV hM hp
      (by rw [Nat.cast_pow]; exact Ideal.pow_mem_pow hp n) inj (fun g hg => B.le_Kω hg.1.2) (hG (L₁ ⊓ L₂))
      (fun L' hL' l => by
        rw [inf_assoc]
        exact isDual (L := B.U ⊓ ⟨L', hL'.isOpen⟩) (inf_le_left.trans B.le_K) v n fun g hg => h₂ g (l hg.2).2)
      (fun E _ _ x => let ⟨L, h⟩ := sm E x; ⟨_, hG L, h⟩) (c.h1 (short_coker hα (inj _ ((kills_quot 𝔫).anti hJ))) c.bot le_rfl (hPb h.2) h.2) E h.1
      fun g hg => h₁ E h.1 g hg.1
    refine ⟨LinearMap.linearProjOfIsCompl _ _ (inj E h.1) H, fun _ _ m x => ?_⟩
    conv_rhs => rw [← LinearMap.ker_linearProjOfIsCompl _ _ (inj E h.1) H]
    rw [LinearMap.mem_ker, map_sub, LinearMap.linearProjOfIsCompl_apply_left, sub_eq_zero]
  choose r hr using this
  have ri : ∀ {E : Type} [AddCommGroup E] [Module C E], Kills (𝔫 ^ n) E → ∀ v ∈ Pb, ∀ x, r E v (α.app E x) = x :=
    fun k v hv x => (hr _ v k hv _ _).2 (by simp)
  have re : ∀ {E : Type} [AddCommGroup E] [Module C E], Kills (𝔫 ^ n) E → ∀ v ∈ Pb, ∀ (g : D.GK) m,
      r E ((g : 𝔾 p) • v) (AM.ρ E g m) = AV.ρ E g (r E v m) := by
    intro E _ _ k v hv g m
    rw [hr E _ k (st _ g.2 v hv), hα, ← map_sub, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ ((hr E v k hv m _).1 rfl)
    rintro _ ⟨x, hx, y, rfl⟩
    exact Submodule.subset_span ⟨g * x * g⁻¹, ⟨⟨Place.conj_mem_D_smul.2 hx.1.1, B.conj_mem _ (D.setting_le_conjugationFixedField g.2) _ hx.1.2⟩,
      (L₁ ⊓ L₂).conj_mem _ (D.setting_le_conjugationFixedField g.2) _ hx.2⟩, AM.ρ E g y, by simp⟩
  have k := (kills_quot 𝔫).anti hJ
  refine ⟨r, ri, re, fun k k' v hv f m => ?_, fun m => c.injective hPb st (r _) (ri k) (re k)⟩
  rw [hr _ v k' hv, α.nat, ← map_sub]
  exact map_mem_aug (AM.nat f) ((hr _ v k hv m _).1 rfl)

end ArtinSoluble.R.Local
