import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Marking.Stage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Marking.Wild
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime]

theorem inv_mem_fin {G : Type} [Group G] [Finite G] (M : Submonoid G) {x : G} (hx : x ∈ M) : x⁻¹ ∈ M := by
  have h := pow_orderOf_eq_one x
  have hpos := orderOf_pos x
  have : x ^ (orderOf x - 1) = x⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hpos, h]
  exact this ▸ pow_mem hx _

theorem f_one {G : Type} [Group G] {Hb : Subgroup (𝔾 p)} {f : 𝔾 p → G} (mul : ∀ g ∈ Hb, ∀ h ∈ Hb, f (g * h) = f g * f h) :
    f 1 = 1 := by
  have := mul 1 Hb.one_mem 1 Hb.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem closedSub {Hb : Subgroup (𝔾 p)} (hc : IsClosed (Hb : Set (𝔾 p))) {G : Type} [Group G] [Finite G] {f : 𝔾 p → G}
    (mul : ∀ g ∈ Hb, ∀ h ∈ Hb, f (g * h) = f g * f h) (lc : IsLocallyConstant fun g : Hb => f g) (M : Submonoid G) :
    ∃ H : Subgroup (𝔾 p), IsClosed (H : Set (𝔾 p)) ∧ ∀ g, g ∈ H ↔ g ∈ Hb ∧ f g ∈ M := by
  have finv : ∀ g ∈ Hb, f g⁻¹ = (f g)⁻¹ := fun g hg => by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← mul g hg _ (inv_mem hg), mul_inv_cancel, f_one mul]
  let H : Subgroup (𝔾 p) :=
    { carrier := {g | g ∈ Hb ∧ f g ∈ M}
      mul_mem' := fun {g h} hg hh => ⟨mul_mem hg.1 hh.1, by rw [mul g hg.1 h hh.1]; exact mul_mem hg.2 hh.2⟩
      one_mem' := ⟨one_mem _, by rw [f_one mul]; exact one_mem _⟩
      inv_mem' := fun {g} hg => ⟨inv_mem hg.1, by rw [finv g hg.1]; exact inv_mem_fin M hg.2⟩ }
  refine ⟨H, ?_, fun g => Iff.rfl⟩
  have hcl : IsClosed {x : Hb | f x ∈ M} := by
    have := lc ((M : Set G)ᶜ)
    exact isOpen_compl_iff.1 this
  have := hc.isClosedMap_subtype_val _ hcl
  convert this using 1
  ext g
  exact ⟨fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩, fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩⟩

theorem isPair_limit {K : LimitField p} {w : Place p} {τ φ : 𝔾 p} (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) :
    IsPair (K : Subgroup (𝔾 p)) w 0 τ φ := by
  classical
  have mov : w.IsMoving := hq.moving
  have hτ : Place.IsTau (K : Subgroup (𝔾 p)) w τ := hq.isTau
  have hφ : Place.IsFrob (K : Subgroup (𝔾 p)) w φ := hq.isFrob
  have τIK : τ ∈ w.I ⊓ (K : Subgroup (𝔾 p)) := hτ.1
  have τDK : τ ∈ w.D ⊓ (K : Subgroup (𝔾 p)) := ⟨w.I_le_D τIK.1, τIK.2⟩
  have φDK : φ ∈ w.D ⊓ (K : Subgroup (𝔾 p)) := ⟨hφ.mem_D, hφ.mem⟩
  have cIK : IsClosed ((w.I ⊓ (K : Subgroup (𝔾 p)) : Subgroup (𝔾 p)) : Set (𝔾 p)) := w.isClosed_I.inter K.isClosed
  have cDK : IsClosed ((w.D ⊓ (K : Subgroup (𝔾 p)) : Subgroup (𝔾 p)) : Set (𝔾 p)) := w.isClosed_D.inter K.isClosed
  refine ⟨⟨by simpa using τIK, fun G _ _ f hG hf g hg => ?_⟩, ⟨?_, fun G _ _ f hG hf g hg => ?_⟩, ?_⟩
  · obtain ⟨H, hHc, hH⟩ := closedSub cIK hf.mul hf.lc (Submonoid.closure (f '' {τ}))
    have := Cheb.I_le mov hτ hHc ((hH τ).2 ⟨τIK, Submonoid.subset_closure ⟨τ, rfl, rfl⟩⟩) hg
    exact ((hH g).1 this).2
  · intro x hx
    rcases hx with rfl | rfl
    exacts [τDK, φDK]
  · obtain ⟨H, hHc, hH⟩ := closedSub cDK hf.mul hf.lc (Submonoid.closure (f '' {τ, φ}))
    have hτH : τ ∈ H := (hH τ).2 ⟨τDK, Submonoid.subset_closure ⟨τ, by simp, rfl⟩⟩
    have hφH : φ ∈ H := (hH φ).2 ⟨φDK, Submonoid.subset_closure ⟨φ, by simp, rfl⟩⟩
    exact ((hH g).1 (hφ.D_le hHc (Cheb.I_le mov hτ hHc hτH) hφH hg)).2
  · intro G _ _ a b hG hab _
    obtain ⟨f0, h1, h2, -⟩ := Cheb.exists_coords hq
    obtain ⟨N₁, hN₁⟩ := IsPGroup.iff_orderOf.1 hG a
    obtain ⟨N₂, hN₂⟩ := IsPGroup.iff_orderOf.1 hG b
    have ha : a ^ p ^ N₁ = 1 := hN₁ ▸ pow_orderOf_eq_one a
    have hb : b ^ p ^ N₂ = 1 := hN₂ ▸ pow_orderOf_eq_one b
    have : NeZero (p ^ N₁) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have : NeZero (p ^ N₂) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let A : ↥(w.D ⊓ (K : Subgroup (𝔾 p))) → ZMod (p ^ N₁) := fun g => PadicInt.toZModPow N₁ (f0 g).toAdd.1
    let B : ↥(w.D ⊓ (K : Subgroup (𝔾 p))) → ZMod (p ^ N₂) := fun g => PadicInt.toZModPow N₂ (f0 g).toAdd.2
    obtain ⟨f, fapp⟩ : ∃ f : 𝔾 p → G, ∀ (g : 𝔾 p) (h : g ∈ w.D ⊓ (K : Subgroup (𝔾 p))),
        f g = a ^ (A ⟨g, h⟩).val * b ^ (B ⟨g, h⟩).val :=
      ⟨fun g => if h : g ∈ w.D ⊓ (K : Subgroup (𝔾 p)) then a ^ (A ⟨g, h⟩).val * b ^ (B ⟨g, h⟩).val else 1,
        fun g h => dif_pos h⟩
    refine ⟨f, ⟨fun g hg h hh => ?_, ?_, fun w' hw' => absurd trivial hw'⟩, ?_, ?_⟩
    · rw [fapp g hg, fapp h hh, fapp _ (mul_mem hg hh)]
      have e : (⟨g * h, mul_mem hg hh⟩ : ↥(w.D ⊓ (K : Subgroup (𝔾 p)))) = ⟨g, hg⟩ * ⟨h, hh⟩ := rfl
      have hA : A ⟨g * h, mul_mem hg hh⟩ = A ⟨g, hg⟩ + A ⟨h, hh⟩ := by
        simp only [A]; rw [e, map_mul, toAdd_mul, Prod.fst_add, map_add]
      have hB : B ⟨g * h, mul_mem hg hh⟩ = B ⟨g, hg⟩ + B ⟨h, hh⟩ := by
        simp only [B]; rw [e, map_mul, toAdd_mul, Prod.snd_add, map_add]
      rw [hA, hB, pow_val_add ha, pow_val_add hb]
      have hc1 := (Commute.pow_pow hab.symm (B ⟨g, hg⟩).val (A ⟨h, hh⟩).val).eq
      calc a ^ (A ⟨g, hg⟩).val * a ^ (A ⟨h, hh⟩).val * (b ^ (B ⟨g, hg⟩).val * b ^ (B ⟨h, hh⟩).val)
          = a ^ (A ⟨g, hg⟩).val * (a ^ (A ⟨h, hh⟩).val * b ^ (B ⟨g, hg⟩).val) * b ^ (B ⟨h, hh⟩).val := by group
        _ = a ^ (A ⟨g, hg⟩).val * (b ^ (B ⟨g, hg⟩).val * a ^ (A ⟨h, hh⟩).val) * b ^ (B ⟨h, hh⟩).val := by rw [hc1]
        _ = _ := by group
    · have lcA : IsLocallyConstant A := (Qb.isLocallyConstant_toZModPow N₁).comp_continuous
        (continuous_fst.comp (continuous_toAdd.comp f0.continuous))
      have lcB : IsLocallyConstant B := (Qb.isLocallyConstant_toZModPow N₂).comp_continuous
        (continuous_snd.comp (continuous_toAdd.comp f0.continuous))
      have := (lcA.prodMk lcB).comp (fun z : ZMod (p ^ N₁) × ZMod (p ^ N₂) => a ^ z.1.val * b ^ z.2.val)
      convert this using 1
      funext g
      exact fapp g g.2
    · rw [fapp _ τDK]
      have e1 : A ⟨τ, τDK⟩ = 1 := by simp only [A, h1 ⟨τ, τDK⟩ rfl, toAdd_ofAdd, map_one]
      have e2 : B ⟨τ, τDK⟩ = 0 := by simp only [B, h1 ⟨τ, τDK⟩ rfl, toAdd_ofAdd, map_zero]
      rw [e1, e2, pow_val_one ha, ZMod.val_zero, pow_zero, mul_one]
    · rw [fapp _ φDK]
      have e1 : A ⟨φ, φDK⟩ = 0 := by simp only [A, h2 ⟨φ, φDK⟩ rfl, toAdd_ofAdd, map_zero]
      have e2 : B ⟨φ, φDK⟩ = 1 := by simp only [B, h2 ⟨φ, φDK⟩ rfl, toAdd_ofAdd, map_one]
      rw [e1, e2, pow_val_one hb, ZMod.val_zero, pow_zero, one_mul]

end ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
