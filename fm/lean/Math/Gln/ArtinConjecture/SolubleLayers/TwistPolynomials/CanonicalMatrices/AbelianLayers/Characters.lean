import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.Blocks
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Frame
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Defs
noncomputable section
namespace ArtinSoluble.G.Can.Exp
open R Ctx
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L : D.Layer} {χ : C.UnitValuedFunctions} {M M' : LimitField p}
  {N N' : Subgroup L.Gal} {x y : L.Gal →* C.Oˣ} {v : Place p}

instance : Roots C.O := ⟨fun _ _ => inferInstance⟩

open Classical in
def toGlobalCharacter : (L.Gal →* C.Oˣ) →* C.UnitValuedFunctions :=
  .mk' (fun x g => if h : g ∈ D.K then x (L.toGal ⟨g, h⟩) else 1) fun x y => funext fun g => by
    by_cases h : g ∈ D.K <;> simp [h]

theorem toCh_eq_apply_toGal (x : L.Gal →* C.Oˣ) {g} (h : g ∈ D.K) : toGlobalCharacter x g = x (L.toGal ⟨g, h⟩) := dif_pos h

theorem toCh_eq_one_of_mem (x : L.Gal →* C.Oˣ) (g) (h : g ∈ L.U) : toGlobalCharacter x g = 1 := by
  rw [toCh_eq_apply_toGal x (L.le_K h), L.toGal_eq_one.2 h, map_one]

variable (C L) in
def omG : L.Gal →* C.Oˣ := (Units.map (Int.castRingHom C.O).toMonoidHom).comp L.ωGal

variable (L) in
def sg : L.Gal := L.toGal D.σK

theorem toCh_omG_eq_om {g} (h : g ∈ D.K) : toGlobalCharacter (omG C L) g = C.om g := toCh_eq_apply_toGal _ h

theorem omega_involution_eq_neg_one : omG C L (sg L) = -1 := by ext; simp [omG, sg]

theorem involution_mul_self : sg L * sg L = 1 := (L.toGal_eq_one (g := D.σK * D.σK)).2 (L.N_le D.σ_sq)

theorem omega_toGal_eq_one_iff (g : D.GK) : omG C L (L.toGal g) = 1 ↔ ↑g ∈ D.Kω := by
  rw [D.mem_Kω, and_iff_right (show ↑g ∈ D.K from g.2), Units.ext_iff]
  exact Int.cast_eq_one.trans Units.val_eq_one

variable (C) in
theorem omega_eq_one_or_mul_involution (g) : omG C L g = 1 ∨ omG C L (g * sg L) = 1 := by
  rw [map_mul, omega_involution_eq_neg_one]
  refine (Int.units_eq_one_or (L.ωGal g)).imp ?_ ?_ <;> intro h <;> ext <;> simp [omG, h]

variable (C L) in
theorem exists_pow : ∃ k, ∀ g, omG C L g = 1 → g ^ p ^ k = 1 :=
  L.exists_pow_toGal_eq_one.imp fun _ h => L.toGal_surjective.forall.2 fun g e => h g ((omega_toGal_eq_one_iff g).1 e)

theorem pow_eq_one_of_involution {n : ℕ} (hn : ∀ g, omG C L g = 1 → g ^ n = 1) (h : x (sg L) = 1) (g) : x g ^ n = 1 := by
  rcases omega_eq_one_or_mul_involution C g with e | e <;> simpa [h] using congrArg x (hn _ e)

theorem exists_branch (x : L.Gal →* C.Oˣ) : ∃ (y : L.Gal →* C.Oˣ) (b : Bool), y (sg L) = 1 ∧ x = y * cond b (omG C L) 1 := by
  rcases (Units.inv_eq_self_iff (x (sg L))).1 (inv_eq_of_mul_eq_one_left (by rw [← map_mul, involution_mul_self, map_one])) with e | e
  exacts [⟨x, false, e, by simp⟩, ⟨x / omG C L, true, by simp [e, omega_involution_eq_neg_one], by simp⟩]

theorem mul_cond_mul_toCh_apply (χ : C.UnitValuedFunctions) (y : L.Gal →* C.Oˣ) (b) :
    ∀ g ∈ D.K, (χ * cond b C.om 1 * toGlobalCharacter y) g = (χ * toGlobalCharacter (y * cond b (omG C L) 1)) g := fun g h => by
  cases b <;> simp [toCh_omG_eq_om h, mul_assoc, mul_comm (C.om g)]

theorem isChar_and_isFin_toCh (hM : M ≤ D.K) (h : x (sg L) = 1 ∨ M ≤ D.Kω) : C.IsChar M (toGlobalCharacter x) ∧ C.IsFin M (toGlobalCharacter x) := by
  obtain ⟨k, hk⟩ := exists_pow C L
  have h1 : ∀ g ∈ M, toGlobalCharacter x g ^ p ^ k = 1 := fun g hg => by
    rw [toCh_eq_apply_toGal x (hM hg)]
    exact h.elim (pow_eq_one_of_involution hk · _) fun h => by rw [← map_pow, hk _ ((omega_toGal_eq_one_iff _).2 (h hg)), map_one]
  have h2 := isChar_of_finite hM (fun g hg l hl => by
    rw [toCh_eq_apply_toGal x (hM hg), toCh_eq_apply_toGal x (hM hl), toCh_eq_apply_toGal x (hM (mul_mem hg hl)), ← map_mul]; rfl) (toCh_eq_one_of_mem x) h1
  exact ⟨h2, .inl h2, k, fun g hg => by rw [pow_mul', h1 g hg, one_pow]⟩

theorem isFin_cond : ∀ b, C.IsFin D.K (cond b C.om 1)
  | true => isFin_omega
  | false => isFin_one le_rfl

theorem cond_triv (b g) (h : g ∈ L.U) : (cond b C.om 1) g = 1 := by
  cases b
  exacts [rfl, (toCh_omG_eq_om (L.le_K h)).symm.trans (toCh_eq_one_of_mem _ g h)]

variable (M N) in
structure Fix : Prop where
  le : M ≤ D.K
  mem : ∀ g : D.GK, ↑g ∈ M ↔ L.toGal g ∈ N

theorem fix_K : Fix D.K (⊤ : Subgroup L.Gal) := ⟨le_rfl, fun g => iff_of_true g.2 trivial⟩
theorem fix_Kω : Fix D.Kω (omG C L).ker := ⟨fun _ h => (D.mem_Kω.1 h).1, fun g => (omega_toGal_eq_one_iff g).symm⟩
theorem fix_U : Fix L.U (⊥ : Subgroup L.Gal) := ⟨L.le_K, fun _ => L.toGal_eq_one.symm⟩

theorem Fix.mono (h : Fix M N) (h' : Fix M' N') (le : N ≤ N') : M ≤ M' := fun g hg =>
  (h'.mem ⟨g, h.le hg⟩).2 (le ((h.mem _).1 hg))

theorem exists_fix (N : Subgroup L.Gal) : ∃ M, Fix M N :=
  ⟨⟨(N.comap L.toGal).map (Subgroup.subtype _), Subgroup.isOpen_mono (H₁ := L.U.toSubgroup)
    (fun g h => ⟨⟨g, L.le_K h⟩, show L.toGal _ ∈ N by rw [L.toGal_eq_one.2 h]; exact N.one_mem, rfl⟩) L.U.isOpen⟩,
    fun _ h => Subgroup.map_subtype_le _ h, fun _ => Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)⟩

theorem Fix.congr (h : Fix M N) (e : ∀ g ∈ N, x g = y g) (χ : C.UnitValuedFunctions) : ∀ g ∈ M, (χ * toGlobalCharacter x) g = (χ * toGlobalCharacter y) g :=
  fun g hg => by simp only [Pi.mul_apply, toCh_eq_apply_toGal _ (h.le hg), e _ ((h.mem ⟨g, h.le hg⟩).1 hg)]

theorem P_congr {ι B : Type} [CommRing B] {χ' : C.UnitValuedFunctions} (h : ∀ g ∈ M, χ g = χ' g) (j : C.O →+* B) (w : ι → Place p) :
    C.P M j χ w = C.P M j χ' w := by
  unfold Ctx.P Ctx.A; rw [coef_congr h]

theorem exists_reps (O : Type) [CommRing O] [IsDomain O] [Roots O] {Δ : Type} [CommGroup Δ] [Fintype Δ] (N N' : Subgroup Δ) :
    ∃ (σ : Type) (_ : Fintype σ) (e : σ → Δ →* Oˣ), Fintype.card σ = N'.relIndex N ∧ (∀ s, ∀ g ∈ N', e s g = 1) ∧
      (∀ s s', (∀ g ∈ N, e s g = e s' g) → s = s') ∧ ∀ x : Δ →* Oˣ, N' ≤ x.ker → ∃ s, ∀ g ∈ N, e s g = x g := by
  classical
  let H := N.map (QuotientGroup.mk' N')
  let _ := @Fintype.ofFinite (H →* Oˣ) finite_dual
  choose e he using MonoidHom.restrict_surjective O H
  refine ⟨H →* Oˣ, inferInstance, fun s => (e s).comp (QuotientGroup.mk' N'), ?_,
    fun s g h => by simp [(QuotientGroup.eq_one_iff g).2 h], fun s s' h => ?_,
    fun x h => ⟨(QuotientGroup.lift N' x h).comp H.subtype, fun g hg => DFunLike.congr_fun (he _) ⟨g, g, hg, rfl⟩⟩⟩
  · rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, ← Subgroup.relIndex_ker,
      QuotientGroup.ker_mk']
  · rw [← he s, ← he s']
    exact MonoidHom.ext (by rintro ⟨_, g, hg, rfl⟩; exact h g hg)

theorem through_mul {η : C.UnitValuedFunctions} (hχ : C.IsChar D.K χ) (t : C.Through D.K χ v) (s : v.Split D.K L.U) (h1 : L.U ≤ M)
    (h2 : M ≤ D.K) (hη : ∀ g ∈ L.U, η g = 1) : C.Through M (χ * η) v := by
  have hI := PlaceDescent.I_le_of_split s t.unram
  have t := t.mono le_rfl (.inl hχ) h2 fun _ h => h1 (hI h)
  have f := (C.mark_isDeep h2 t.line t.unram).isFrob
  exact ⟨t.line, t.unram, fun g h k => by simp [t.unr g h k, hη g (hI h)], by
    rw [Pi.mul_apply, hη _ (s ⟨f.mem_D, h2 f.mem⟩), mul_one, t.eq]⟩

variable (L χ) in
structure Fit : Prop where
  safe : L.Safe
  abelian : L.Abelian
  isChar : C.IsChar D.K χ
  through : ∀ q : D.Probe, C.Through D.K χ q.w
  moves : C.MovesOn D.K L.U χ
  reg : ∀ b, C.Reg D.K (χ * cond b C.om 1)

namespace Fit
variable (h : Fit L χ)
include h

theorem red_eq (e : y (sg L) = 1) (b) : C.Reg D.K (χ * toGlobalCharacter (y * cond b (omG C L) 1)) ∧ ∀ Q, L.Splits Q →
    C.P D.K C.red (χ * toGlobalCharacter (y * cond b (omG C L) 1)) (fun q : Q => q.1.w) =
      C.P D.K C.red (χ * cond b C.om 1) fun q : Q => q.1.w := by
  obtain ⟨k, hk⟩ := exists_pow C L
  obtain ⟨h1, h2⟩ := (h.reg b).mul (isChar_and_isFin_toCh le_rfl (.inl e)).1 (RingHom.ker_ne_top C.red)
    (fun g hg => by simp [toCh_eq_apply_toGal y hg, PlaceDescent.red_root (pow_eq_one_of_involution hk e _)])
    fun v hv => (h.moves v hv).imp (fun u g h1 h2 => toCh_eq_one_of_mem y g (u ⟨h1, h2⟩))
      (IsChar'.moves_iff (.inl h.isChar) le_rfl (isFin_cond b)).2
  refine ⟨h1.congr (mul_cond_mul_toCh_apply χ y b), fun Q hQ => ?_⟩
  rw [← P_congr (mul_cond_mul_toCh_apply χ y b)]
  refine funext₂ fun t J => (RingHom.sub_mem_ker_iff _).1 (h2 t _ (Set.toFinite _) ?_)
  rintro _ ⟨q, -, rfl⟩
  rw [mul_assoc]
  constructor <;> exact through_mul h.isChar (h.through q) (hQ.split q q.2) L.le_K le_rfl fun g hg => by
    simp only [Pi.mul_apply, cond_triv b g hg, toCh_eq_one_of_mem y g hg, mul_one]

theorem reg_K (x : L.Gal →* C.Oˣ) : C.Reg D.K (χ * toGlobalCharacter x) := by
  obtain ⟨y, b, e, rfl⟩ := exists_branch x
  exact (h.red_eq e b).1

theorem dual (f : Fix M N) (f' : Fix M' N') (le : N' ≤ N) (k : (x (sg L) = 1 ∧ M = D.K ∧ M' = D.Kω) ∨ M ≤ D.Kω) :
    ∃ (σ : Type) (_ : Fintype σ) (e : σ → L.Gal →* C.Oˣ), C.Dual M M' (fun s => toGlobalCharacter (e s)) ∧
      C.IsChar M (χ * toGlobalCharacter x) ∧ C.MovesOn M M' (χ * toGlobalCharacter x) ∧
      (∀ s, ∀ g ∈ N', e s g = 1) ∧ ∀ x : L.Gal →* C.Oˣ, N' ≤ x.ker → ∃ s, ∀ g ∈ N, e s g = x g := by
  let _ : CommGroup L.Gal := { mul_comm := h.abelian.mul_comm }
  obtain ⟨σ, _, e, h1, h2, h3, h4⟩ := exists_reps C.O N N'
  have rL := (IsLayer.isFld (.inr ⟨L, h.safe, rfl⟩)).reached
  have idx : M'.toSubgroup.relIndex M = N'.relIndex N := by
    rw [← Subgroup.relIndex_subgroupOf (L := D.K.toSubgroup) f.le,
      show M.toSubgroup.subgroupOf D.K.toSubgroup = N.comap L.toGal from Subgroup.ext f.mem,
      show M'.toSubgroup.subgroupOf D.K.toSubgroup = N'.comap L.toGal from Subgroup.ext f'.mem,
      Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective L.toGal_surjective]
  have hx := isChar_and_isFin_toCh f.le (k.imp_left And.left)
  refine ⟨σ, inferInstance, e, ⟨k.elim (fun k => k.2.1 ▸ .K) (rL.of_le (fix_U.mono f bot_le)),
    k.elim (fun k => k.2.2 ▸ .Kω) fun k => rL.of_le (fix_U.mono f' bot_le) ((f'.mono f le).trans k), f'.mono f le,
    k.imp And.right fun k => ?_, h1.trans idx.symm, fun s g hg l hl => ?_,
    fun s g hg => (toCh_eq_apply_toGal _ (f'.le hg)).trans (h2 s _ ((f'.mem _).1 hg)),
    fun s s' k => h3 s s' (L.toGal_surjective.forall.2 fun g hg => ?_)⟩, (h.isChar.mono f.le).mul hx.1,
    fun v hv => (h.moves v hv).imp (fun u g hg => fix_U.mono f' bot_le (u ⟨hg.1, f.le hg.2⟩))
      (IsChar'.moves_iff (.inl h.isChar) f.le hx.2).2, h2, h4⟩
  · rw [idx]
    refine IsPGroup.index (fun ⟨g, hg⟩ => L.exists_pow_toGal_eq_one.imp fun n hn => Subtype.ext ?_) _
    obtain ⟨g, rfl⟩ := L.toGal_surjective g
    exact hn g (k ((f.mem g).2 hg))
  · rw [toCh_eq_apply_toGal _ (f.le hg), toCh_eq_apply_toGal _ (f.le hl), toCh_eq_apply_toGal _ (f.le (mul_mem hg hl)), ← map_mul]; rfl
  · simpa only [toCh_eq_apply_toGal _ g.2] using k g ((f.mem g).2 hg)

omit h in
theorem exists_even (x : L.Gal →* C.Oˣ) : ∃ y : L.Gal →* C.Oˣ, y (sg L) = 1 ∧ ∀ g ∈ (omG C L).ker, y g = x g := by
  obtain ⟨y, b, e, rfl⟩ := exists_branch x
  exact ⟨y, e, fun g (hg : _ = _) => by cases b <;> simp [hg]⟩

theorem reg_fix (f : Fix M N) (le : N ≤ (omG C L).ker) (x : L.Gal →* C.Oˣ) : C.Reg M (χ * toGlobalCharacter x) := by
  obtain ⟨σ, _, e, d, h1, h2, -⟩ := h.dual (x := x) fix_Kω f le (.inr le_rfl)
  refine (d.reg_iff h1 h2).2 fun s => ?_
  rw [mul_assoc, ← map_mul]
  obtain ⟨y, hy, k⟩ := exists_even (x * e s)
  obtain ⟨σ, _, e, d, h1, h2, -⟩ := h.dual fix_K (fix_Kω (C := C)) le_top (.inl ⟨hy, rfl, rfl⟩)
  exact ((d.reg_iff h1 h2).2 fun s => by rw [mul_assoc, ← map_mul]; exact h.reg_K _).congr (fix_Kω.congr k χ)

theorem split_and_through_of_mem_primesUnderProbes {Q} (hQ : L.Splits Q) (hv : v ∈ Setting.primesUnderProbes Q) (f : Fix M N) (x : L.Gal →* C.Oˣ) :
    v.Split D.K L.U ∧ C.Through M (χ * toGlobalCharacter x) v := by
  obtain ⟨q, hq, g, hg, rfl⟩ := hv
  have : (g • q.w).Split D.K L.U := by
    rw [← PlaceDescent.deg_eq_one, PlaceDescent.deg_smul (PlaceDescent.self_conj hg) (IsLayer.conj_mem (.inr ⟨L, h.safe, rfl⟩) g (D.setting_le_conjugationFixedField hg)),
      PlaceDescent.deg_eq_one]
    exact hQ.split q hq
  exact ⟨this, through_mul h.isChar ((h.through q).smul le_rfl (.inl h.isChar) hg) this (fix_U.mono f bot_le) f.le
    (toCh_eq_one_of_mem x)⟩

theorem zeros {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Q} (hQ : L.Splits Q)
    (f : Fix M N) (f' : Fix M' N') (le : N' ≤ N) (le' : N' ≤ (omG C L).ker) (k : (M = D.K ∧ M' = D.Kω) ∨ M ≤ D.Kω)
    {w : ι → Place p} {w' : ι' → Place p} {π} (o : Over M M' w w' π) (hw : ∀ i, w i ∈ Setting.primesUnderProbes Q)
    (hw' : ∀ i, w' i ∈ Setting.primesUnderProbes Q) (x : L.Gal →* C.Oˣ) (e t) :
    ev (C.P M' C.inc (χ * toGlobalCharacter x) w' e) (t ∘ π) = 0 ↔
      ∃ y : L.Gal →* C.Oˣ, (∀ g ∈ N', y g = x g) ∧ ev (C.P M C.inc (χ * toGlobalCharacter y) w e) t = 0 := by
  obtain ⟨z, hz, ez⟩ := exists_even x
  replace ez := fun g hg => ez g (le' hg)
  obtain ⟨σ, _, η, d, h1, h2, h3, h4⟩ := h.dual f f' le (k.imp_left (And.intro hz))
  have h5 : ∀ y : L.Gal →* C.Oˣ, C.down M M' (χ * toGlobalCharacter y) w t = t := fun y => funext fun i => by
    obtain ⟨s, th⟩ := h.split_and_through_of_mem_primesUnderProbes hQ (hw i) f y
    rw [down, if_pos th, PlaceDescent.deg_eq_one.2 fun g hg => fix_U.mono f' bot_le (s ⟨hg.1, f.le hg.2⟩)]
    simp
  rw [← P_congr (f'.congr ez χ),
    IsArtinFormalismSituation.artin ⟨d, o, h1, h2, h.reg_fix f' le' z, fun a => (h.split_and_through_of_mem_primesUnderProbes hQ (hw' a) f' z).2⟩, Finset.prod_eq_zero_iff]
  simp only [mul_assoc, ← map_mul, h5]
  refine ⟨fun ⟨s, _, hs⟩ => ⟨_, fun g hg => by simp [h3 s g hg, ez g hg], hs⟩, fun ⟨y, e, hy⟩ => ?_⟩
  obtain ⟨s, hs⟩ := h4 (y / z) fun g hg => by simp [e g hg, ez g hg]
  exact ⟨s, Finset.mem_univ _, by rwa [P_congr (f.congr (y := y) (fun g hg => by simp [hs g hg]) χ)]⟩

end Fit
end ArtinSoluble.G.Can.Exp
