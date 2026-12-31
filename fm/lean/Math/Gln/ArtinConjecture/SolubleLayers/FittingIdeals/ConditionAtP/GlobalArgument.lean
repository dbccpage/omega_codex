import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.NonsplitExtension
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.CyclicLifting
namespace ArtinSoluble.R.Local
open DiscreteCohomology Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {R : Type} [CommRing R]
  {V M Q : Type} [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]

structure Core (T : D.Tower) (Bl : D.Layer) (Pb : Set (Place p)) (ρV : Representation R D.GK V) (ρM : Representation R D.GK M)
    (i : V →ₗ[R] M) : Prop where
  bot : T.Bot Bl
  char : ∀ m : M, p • m = 0
  fixed : ∀ m, ∃ L, T.Mem L ∧ m ∈ Z0 ρM L.U
  triv : TrivialOn ρV D.K1
  onto : ∀ B, T.Bot B → B ≤ Bl → ∀ y ∈ Z1p ρM B.U, ∃ B', T.Ext (pPlaces p) B B' ∧ ∃ h ∈ Z1p ρV B'.U,
    (fun g => y g - i (h g)) ∈ B1 ρM B'.U
  ker : ∀ B, T.Bot B → B ≤ Bl → ∀ h ∈ Z1p ρV B.U, (∃ B', T.Ext (pPlaces p) B B' ∧ (fun g => i (h g)) ∈ B1 ρM B'.U) ↔
    ∀ v ∈ Pb, ∀ g : D.GK, (g : 𝔾 p) ∈ v.D ⊓ B.U → h g = 0
  sep : ∀ a ∈ Z0 ρM D.Kω, a ≠ 0 → ∃ v ∈ pPlaces p, ∀ B, T.Bot B → ∀ b ∈ Z0 ρM B.U, ∀ t : D.GK, (t : 𝔾 p) ∈ v.D →
    ρM t b - b ≠ a

variable {T : D.Tower} {Pb : Set (Place p)} {ρV : Representation R D.GK V} {ρM : Representation R D.GK M}
  {ρQ : Representation R D.GK Q} {i : V →ₗ[R] M} {π : M →ₗ[R] Q} {Bl B : D.Layer} {v : Place p}

theorem exists_global_one (hρ : T.IsModule ρM) (hB : T.Bot B) (hv : v ∈ pPlaces p) {x : D.GK → M}
    (hx : x ∈ Z1 ρM (v.D ⊓ B.U)) : ∃ B', T.Ext (pPlaces p) B B' ∧ ∃ h ∈ Z1p ρM B'.U, h - x ∈ B1 ρM (v.D ⊓ B.U) := by
  obtain ⟨B', e, h, hh, H⟩ := hρ.exists_global_reps hB (fun _ : Unit => v) (fun _ => hv) (fun _ _ _ _ _ => rfl)
    (fun _ => x) fun _ => hx
  exact ⟨B', e, h, hh, by simpa using H () 1 (one_mem _)⟩

namespace Core
variable (c : Core T Bl Pb ρV ρM i)
include c

theorem isModule : T.IsModule ρM := ⟨fun m => ⟨1, by simpa using c.char m⟩, c.fixed⟩

theorem trivialOn_decompositionGroup (hv : v ∈ pPlaces p) : TrivialOn ρV v.D := fun g hg => c.triv g (D.K1_split v hv ⟨hg, D.K_le_F g.2⟩)

variable (S : Short ρV ρM ρQ i π)
include S

theorem exists_ext_mem_coboundaries (hB : T.Bot B) (lB : B ≤ Bl) {y : D.GK → M} (hy : y ∈ Z1p ρM B.U) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ (fun g => π (y g)) ∈ B1 ρQ B'.U := by
  obtain ⟨B', e, h, -, H⟩ := c.onto B hB lB y hy
  exact ⟨B', e, by simpa [S.exact.apply_apply_eq_zero] using map_B1 S.π_comm H⟩

theorem local_cocycle_map_mem_coboundaries (hB : T.Bot B) (lB : B ≤ Bl) (hv : v ∈ pPlaces p) {y : D.GK → M} (hy : y ∈ Z1 ρM (v.D ⊓ B.U)) :
    (fun g => π (y g)) ∈ B1 ρQ (v.D ⊓ B.U) := by
  obtain ⟨B', e, h, hh, H⟩ := exists_global_one c.isModule hB hv hy
  obtain ⟨B'', e', H'⟩ := c.exists_ext_mem_coboundaries S e.bot (e.le.trans lB) hh
  convert sub_mem (B1_anti ((e.trans e').split v hv) H') (map_B1 S.π_comm H) using 1
  ext g; simp

theorem fixed_local (hB : T.Bot B) (lB : B ≤ Bl) (hv : v ∈ pPlaces p) (hb : v ∈ Pb) {m : M} (hm : π m ∈ Z0 ρQ B.U) :
    m ∈ Z0 ρM (v.D ⊓ B.U) := by
  obtain ⟨L, hL, hf⟩ := c.fixed m
  obtain ⟨B', e, o⟩ := hL.exists_over hB
  have : ∀ g : D.GK, (g : 𝔾 p) ∈ B'.U → ∃ x, i x = ρM g m - m := fun g hg =>
    (S.exact _).1 (by rw [map_sub, S.π_comm, hm g (e.le hg), sub_self])
  choose! h hh using this
  have hZ : h ∈ Z1p ρV B'.U := o.mem_Z1p_of_cocycle (fun g hg => S.inj (by rw [hh g hg.2, hf g hg.1]; simp))
    fun a b ha hb => S.inj (by simp [S.i_comm, hh a ha, hh b hb, hh (a * b) (B'.U.mul_mem ha hb)])
  intro g hg
  rw [← e.D_eq hv] at hg
  rw [← sub_eq_zero, ← hh g hg.2, (c.ker B' e.bot (e.le.trans lB) h hZ).1 ⟨B', e.bot.ext_self, m, hh⟩ v hb g hg, map_zero]

theorem global_trivial (hB : T.Bot B) (lB : B ≤ Bl) (hv : v ∈ pPlaces p) (hb : v ∈ Pb) {x : D.GK → Q} (hx : x ∈ Z1p ρQ B.U) :
    x ∈ B1 ρQ (v.D ⊓ B.U) := by
  have sM : Smooth ρM := fun m => by
    obtain ⟨L, -, h⟩ := c.fixed m
    obtain ⟨O, hO, n⟩ := L.U.exists_normal_le
    exact ⟨⟨O, n⟩, fun g hg => h g (hO hg)⟩
  have sQ : Smooth ρQ := S.surj.forall.2 fun m => (sM m).imp fun U h g hg => by rw [← S.π_comm, h g hg]
  obtain ⟨B₁, l, hB₁, hd, ν, hν, t, ht, t1, tp, hker⟩ := exists_step hB hv
  obtain ⟨B₂, e₂, y, hy, ey⟩ := c.isModule.lift_of_local hB₁ (.inr rfl) π S.π_comm (Z1p_anti l hx)
    (fun _ _ => S.surj _) fun w hw => by
      obtain ⟨z, hz, H⟩ := S.exists_obstruction sM (Z1_anti (inf_le_right (a := w.D)) hx.1)
      obtain ⟨y, hy, e⟩ := H (w.D ⊓ B₁.U) (inf_le_inf_left _ l) (mem_B2_of_dvd B.le_K l w
        (fun g hg => D.eps_K g (B.le_K hg)) (hd w hw) (fun a => S.inj (by rw [map_nsmul, c.char, map_zero]))
        (c.trivialOn_decompositionGroup hw) hz)
      exact ⟨y, hy, fun g _ => e g⟩
  obtain ⟨B₃, e₃, q, hq⟩ := c.exists_ext_mem_coboundaries S e₂.bot (e₂.le.trans (l.trans lB)) hy
  have e := e₂.trans e₃
  have dq : ∀ H, (fun g => ρQ g q - q) ∈ B1 ρQ H := fun _ => ⟨q, fun _ _ => rfl⟩
  rw [← Submodule.sub_mem_iff_left _ (dq _)]
  have hx' := sub_mem hx.1 (B1_le_Z1 sQ (dq _))
  have h0 : ∀ g : D.GK, (g : 𝔾 p) ∈ B₃.U → (x - fun g => ρQ g q - q) g = 0 := fun g hg =>
    sub_eq_zero.2 ((ey g (e₃.le hg)).symm.trans (hq g hg))
  generalize (x - fun g => ρQ g q - q) = x' at hx' h0
  obtain ⟨m, hm⟩ := S.surj (x' t)
  have hfix := c.fixed_local S e.bot (e.le.trans (l.trans lB)) hv hb (m := m) fun g hg => by
    have hc : ((t⁻¹ * (g * t) : D.GK) : 𝔾 p) ∈ B₃.U := by
      simpa [mul_assoc] using B₃.conj_mem _ (D.setting_le_conjugationFixedField t⁻¹.2) _ hg
    have := hx'.2 t _ ht.2 (l (e.le hc))
    rw [h0 _ hc, mul_inv_cancel_left, hx'.2 g t (l (e.le hg)) ht.2, h0 g hg] at this
    simpa [hm] using this
  rw [e.D_eq hv] at hfix
  obtain ⟨y', hy', ey'⟩ := S.lift_cyclic (D := v.D ⊓ B.U) (D' := v.D ⊓ B₁.U) c.char (fun g hg => c.trivialOn_decompositionGroup hv g hg.1) hν ht t1
    (fun g hg h => ⟨hg.1, hker g hg h⟩) ⟨v.D.pow_mem ht.1 p, tp⟩ (Z1_anti inf_le_right hx')
    (fun g hg => h0 g (e.split v hv hg)) hm hfix
  exact (c.local_cocycle_map_mem_coboundaries S hB lB hv hy').imp fun q h g hg => (ey' g hg).symm.trans (h g hg)

theorem h1 (hB : T.Bot B) (lB : B ≤ Bl) (hv : v ∈ pPlaces p) (hb : v ∈ Pb) : Z1 ρQ (v.D ⊓ B.U) ≤ B1 ρQ (v.D ⊓ B.U) := by
  intro x hx
  have hQ : T.IsModule ρQ := ⟨S.surj.forall.2 fun m => ⟨1, by rw [pow_one, ← map_nsmul, c.char, map_zero]⟩,
    S.surj.forall.2 fun m => (c.fixed m).imp fun L h => ⟨h.1, fun g hg => by rw [← S.π_comm, h.2 g hg]⟩⟩
  obtain ⟨B', e, h, hh, H⟩ := exists_global_one hQ hB hv hx
  have := c.global_trivial S e.bot (e.le.trans lB) hv hb hh
  rw [e.D_eq hv] at this
  exact (Submodule.sub_mem_iff_right _ this).1 H

omit S in
theorem injective (hPb : Pb ⊆ pPlaces p) (st : IsStable D.K Pb) (r : Place p → M →ₗ[R] V)
    (ri : ∀ v ∈ Pb, ∀ x, r v (i x) = x)
    (re : ∀ v ∈ Pb, ∀ (g : D.GK) m, r ((g : 𝔾 p) • v) (ρM g m) = ρV g (r v m)) {m : M} (hm : ∀ v ∈ Pb, r v m = 0) :
    m = 0 := by
  by_contra h0
  obtain ⟨a, ha, a0, fa⟩ : ∃ a, (∀ v ∈ Pb, r v a = 0) ∧ a ≠ 0 ∧ a ∈ Z0 ρM D.Kω := by
    have : Module (ZMod p) M := AddCommGroup.zmodModule c.char
    obtain ⟨L, -, hL⟩ := c.fixed m
    have hG : IsGalPExt p D.Kω.toSubgroup L.U := Layer.isGalPExt (le_top (a := L))
    have := hG.normal
    obtain ⟨n, hn⟩ := hG.pow_mem
    let W := AddSubgroup.toZModSubmodule p (⨅ v ∈ Pb, LinearMap.ker (r v)).toAddSubgroup
    have hW : ∀ a, a ∈ W ↔ ∀ v ∈ Pb, r v a = 0 := by simp [W]
    have hs : ∀ g : D.GK, ∀ a ∈ W, ρM g a ∈ W := fun g a ha => (hW _).2 fun v hv => by
      have h' := st _ g⁻¹.2 v hv
      simpa using (re _ h' g a).trans (congrArg (ρV g) ((hW a).1 ha _ h'))
    obtain ⟨a, ha, a0, fa⟩ := exists_fixed (toZModRepresentation p (R := R) (ρM.comp (Subgroup.inclusion (H := D.Kω.toSubgroup) D.Kω_le_K)))
      (L.U.toSubgroup.subgroupOf D.Kω) (fun g => ⟨n, hn g g.2⟩) W (fun g => hs _) ((hW m).2 hm) h0 fun g hg => hL _ hg
    exact ⟨a, (hW a).1 ha, a0, fun g hg => fa ⟨g, hg⟩⟩
  have : Module (ZMod (p ^ 1)) M := AddCommGroup.zmodModule (by simpa using c.char)
  obtain ⟨v, hv, sep⟩ := c.sep a fa a0
  obtain ⟨B₀, hB₀, lB, sp, ν, t, ht, hk, hn⟩ := exists_char c.bot hv
  obtain ⟨hν, B₁, l₁, hB₁, h₁⟩ := hn 1
  obtain ⟨B', e, h, hh, b, hb⟩ := c.onto B₀ hB₀ lB (fun g => PadicInt.toZModPow 1 (ν g) • a)
    ⟨character_smul_mem_Z1 hν.1 (Z0_anti B₀.le_Kω fa), fun w hw g h h' => (congrArg (· • a) (hν.2 w hw g h h')).trans (zero_smul _ _)⟩
  obtain ⟨B'', e', b', hb'⟩ := (c.ker B' e.bot (e.le.trans lB) h hh).2 fun w hw g hg => by
    have h1 := re w hw g b
    rw [Place.mem_D.1 hg.1, c.trivialOn_decompositionGroup (hPb hw) g hg.1] at h1
    obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (PadicInt.toZModPow 1 (ν g))
    simpa [← hk, Nat.cast_smul_eq_nsmul, ha w hw, ri w hw, h1] using congrArg (r w) (hb g hg.2)
  have key : ∀ g : D.GK, (g : 𝔾 p) ∈ B''.U → ρM g (b + b') - (b + b') = PadicInt.toZModPow 1 (ν g) • a := fun g hg => by
    rw [map_add, add_sub_add_comm, ← hb g (e'.le hg), ← hb' g hg]; exact sub_add_cancel _ _
  refine sep _ (e'.bot.inf hB₁) (b + b') (fun g hg => ?_) t ht.1 ?_
  · rw [← sub_eq_zero, key g hg.1, toZModPow_eq_zero.2 ((h₁ g (l₁ hg.2)).1 hg.2), zero_smul]
  · rw [key t ((e.trans e').split v hv ⟨ht.1, sp ht⟩), show ν t = 1 by simpa using hk 1, map_one, one_smul]

end Core
end ArtinSoluble.R.Local
