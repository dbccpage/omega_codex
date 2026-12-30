import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteFourierExpansion
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisInduction
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.ResidueField
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.QuadraticRoots
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FractionalIdeals
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.LatticeQuotientRepresentatives
section
open UnitaryTraceFormula.Fl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F]

theorem mem_integers_iff_norm_le_one₁₇ [IsUltrametricDist F] (x : F) : x ∈ oF F ↔ ‖x‖ ≤ 1 := by
  let T : Subring F :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {x y} hx hy => by
        show ‖x * y‖ ≤ 1
        rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
      one_mem' := by simp
      add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simpa using hx }
  have : oF F = T := Subring.closure_eq T
  rw [this]; rfl

class Gd (F : Type) [NormedField F] : Prop where
  ultra : IsUltrametricDist F
  dvr : IsDiscreteValuationRing (oF F)
  fin : ∀ I : Ideal (oF F), I ≠ ⊥ → Finite (oF F ⧸ I)
  frac : ∀ x : F, ∃ r : oF F, r ≠ 0 ∧ (r : F) * x ∈ oF F

attribute [instance] Gd.ultra Gd.dvr

section
variable {q : ℕ} {ϖ : F}

theorem val (h : LF F q ϖ) {x : F} (hx : x ≠ 0) : ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n := by
  have h0 : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne
  have h1 : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ h0).2 h.lt
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 hx) h1
  refine ⟨-(n + 1), ?_⟩
  have e : ‖x * ϖ ^ (n + 1)‖ = ‖x‖ * ‖ϖ‖ ^ (n + 1) := by rw [norm_mul, norm_zpow]
  have hp : 0 < ‖ϖ‖ ^ (n + 1) := zpow_pos h0 _
  have e2 : ‖ϖ‖⁻¹ ^ (n + 1) * ‖ϖ‖ ^ (n + 1) = 1 := by
    rw [inv_zpow, inv_mul_cancel₀ hp.ne']
  have le1 : ‖x * ϖ ^ (n + 1)‖ ≤ 1 := by
    rw [e, ← e2]; exact mul_le_mul_of_nonneg_right hn2 hp.le
  have ge1 : ‖ϖ‖ < ‖x * ϖ ^ (n + 1)‖ := by
    rw [e]
    have : ‖ϖ‖⁻¹ ^ n * ‖ϖ‖ ^ (n + 1) = ‖ϖ‖ := by
      rw [inv_zpow, zpow_add_one₀ h0.ne']; field_simp
    calc ‖ϖ‖ = ‖ϖ‖⁻¹ ^ n * ‖ϖ‖ ^ (n + 1) := this.symm
      _ < ‖x‖ * ‖ϖ‖ ^ (n + 1) := mul_lt_mul_of_pos_right hn1 hp
  have eq1 : ‖x * ϖ ^ (n + 1)‖ = 1 := by
    rcases lt_or_eq_of_le le1 with hl | he
    · exact absurd (h.disc _ hl) (not_le.2 ge1)
    · exact he
  rw [e] at eq1
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_left eq1

theorem isUnit_iff [IsUltrametricDist F] (x : oF F) : IsUnit x ↔ ‖(x : F)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖((u : oF F) : F)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₇ _).1 (u : oF F).2
    have h2 : ‖(((u⁻¹ : (oF F)ˣ) : oF F) : F)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₇ _).1 ((u⁻¹ : (oF F)ˣ) : oF F).2
    have h3 : ‖((u : oF F) : F)‖ * ‖(((u⁻¹ : (oF F)ˣ) : oF F) : F)‖ = 1 := by
      rw [← norm_mul]
      have : ((u : oF F) : F) * (((u⁻¹ : (oF F)ˣ) : oF F) : F) = 1 := by
        rw [← Subring.coe_mul, Units.mul_inv]; rfl
      rw [this, norm_one]
    nlinarith [norm_nonneg ((u : oF F) : F), norm_nonneg (((u⁻¹ : (oF F)ˣ) : oF F) : F)]
  · intro h
    have hx : (x : F) ≠ 0 := by intro h0; simp [h0] at h
    have hm : (x : F)⁻¹ ∈ oF F := (mem_integers_iff_norm_le_one₁₇ _).2 (by rw [norm_inv, h, inv_one])
    exact IsUnit.of_mul_eq_one ⟨_, hm⟩ (Subtype.ext (by simp [hx]))

def pO (h : LF F q ϖ) : oF F :=
  haveI := h.ultra
  ⟨ϖ, (mem_integers_iff_norm_le_one₁₇ _).2 h.lt.le⟩

theorem irr (h : LF F q ϖ) : Irreducible (pO h) := by
  haveI := h.ultra
  have h0 : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne
  constructor
  · intro hu
    have := (isUnit_iff _).1 hu
    have h2 : ‖ϖ‖ = 1 := this
    exact absurd h2 h.lt.ne
  · intro a b hab
    by_contra hc
    push_neg at hc
    have key : ∀ c : oF F, ¬ IsUnit c → ‖(c : F)‖ ≤ ‖ϖ‖ := fun c hc =>
      h.disc _ (lt_of_le_of_ne ((mem_integers_iff_norm_le_one₁₇ _).1 c.2) (fun e => hc ((isUnit_iff _).2 e)))
    have e : ‖ϖ‖ = ‖(a : F)‖ * ‖(b : F)‖ := by
      rw [← norm_mul]; exact congrArg norm (congrArg Subtype.val hab)
    have h1 := key a hc.1
    have h2 := key b hc.2
    have : ‖(a : F)‖ * ‖(b : F)‖ ≤ ‖ϖ‖ * ‖ϖ‖ := mul_le_mul h1 h2 (norm_nonneg _) h0.le
    nlinarith [h.lt]

theorem isDiscreteValuationRing_integers₆ (h : LF F q ϖ) : IsDiscreteValuationRing (oF F) := by
  haveI := h.ultra
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨pO h, irr h, fun {x} hx => ?_⟩
  have h0 : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne
  have hx' : (x : F) ≠ 0 := fun e => hx (Subtype.ext e)
  obtain ⟨n, hn⟩ := val h hx'
  have hn0 : 0 ≤ n := by
    by_contra hc
    have h1 : ‖(x : F)‖ ≤ 1 := (mem_integers_iff_norm_le_one₁₇ _).1 x.2
    have : 1 < ‖ϖ‖ ^ n := by
      have := one_lt_zpow_of_neg₀ h0 h.lt (not_le.1 hc)
      exact this
    linarith
  lift n to ℕ using hn0
  have hu : (x : F) / ϖ ^ n ∈ oF F := (mem_integers_iff_norm_le_one₁₇ _).2 (by
    rw [norm_div, norm_pow, hn, zpow_natCast, div_self (pow_pos h0 _).ne'])
  have hu1 : IsUnit (⟨_, hu⟩ : oF F) := (isUnit_iff _).2 (by
    show ‖(x : F) / ϖ ^ n‖ = 1
    rw [norm_div, norm_pow, hn, zpow_natCast, div_self (pow_pos h0 _).ne'])
  refine ⟨n, ?_⟩
  obtain ⟨u, hu2⟩ := hu1
  refine ⟨u, Subtype.ext ?_⟩
  have : (((u : oF F)) : F) = (x : F) / ϖ ^ n := by rw [hu2]
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow, this]
  show ϖ ^ n * ((x : F) / ϖ ^ n) = x
  field_simp [h.ne]

theorem finite_quotient_span_uniformizer (h : LF F q ϖ) : Finite (oF F ⧸ Ideal.span {pO h}) := by
  haveI := h.ultra
  obtain ⟨s, hs, h1, h2, h3⟩ := h.card
  let f : s → oF F ⧸ Ideal.span {pO h} := fun y => Ideal.Quotient.mk _ ⟨y.1, (mem_integers_iff_norm_le_one₁₇ _).2 (h1 _ y.2)⟩
  refine Finite.of_surjective f fun z => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, hy, hxy⟩ := h3 x ((mem_integers_iff_norm_le_one₁₇ _).1 x.2)
  refine ⟨⟨y, hy⟩, ?_⟩
  show Ideal.Quotient.mk _ _ = _
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  have hle := h.disc _ hxy
  have hm : ((y : F) - x) / ϖ ∈ oF F := (mem_integers_iff_norm_le_one₁₇ _).2 (by
    rw [norm_div, norm_sub_rev, div_le_one (norm_pos_iff.2 h.ne)]; exact hle)
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  show ((y : F) - x) / ϖ * ϖ = y - x
  field_simp [h.ne]

theorem gd (h : LF F q ϖ) : Gd F := by
  haveI := h.ultra
  haveI := isDiscreteValuationRing_integers₆ h
  refine ⟨h.ultra, isDiscreteValuationRing_integers₆ h, fun I hI => ?_, fun x => ?_⟩
  · obtain ⟨n, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI (irr h)
    haveI := finite_quotient_span_uniformizer h
    rw [← Ideal.span_singleton_pow]
    exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n
  · by_cases hx : x = 0
    · exact ⟨1, one_ne_zero, by simp [hx, zero_mem]⟩
    obtain ⟨n, hn⟩ := val h hx
    have h0 : 0 < ‖ϖ‖ := norm_pos_iff.2 h.ne
    have hpn : (pO h) ^ n.natAbs ≠ 0 := pow_ne_zero _ (irr h).ne_zero
    refine ⟨(pO h) ^ n.natAbs, hpn, (mem_integers_iff_norm_le_one₁₇ _).2 ?_⟩
    have : (((pO h) ^ n.natAbs : oF F) : F) = ϖ ^ n.natAbs := rfl
    rw [this, norm_mul, norm_pow, hn, ← zpow_natCast, ← zpow_add₀ h0.ne']
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (n.natAbs : ℤ) + n by omega)
    rw [hk, zpow_natCast]; exact pow_le_one₀ h0.le h.lt.le
end
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open UnitaryTraceFormula.Fl Module
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.SchwartzProductAlgebras
variable {F : Type} [NormedField F] [Gd F]
variable {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']

instance frO : IsFractionRing (oF F) F := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨r, hr, hz⟩ := Gd.frac z
  refine ⟨⟨_, hz⟩, r, ?_⟩
  have : (r : F) ≠ 0 := fun e => hr (Subtype.ext e)
  show z = ((r : F) * z) / (r : F)
  field_simp

abbrev Sp (s : Set V) : Submodule (oF F) V := Submodule.span (oF F) s

theorem smul_mem_lat {N : Submodule (oF F) V} (hN : Lat (F := F) N) (x : V) : ∃ r : oF F, r ≠ 0 ∧ r • x ∈ N := by
  have hx : x ∈ Submodule.span F (N : Set V) := by rw [hN.2]; trivial
  induction hx using Submodule.span_induction with
  | mem x h => exact ⟨1, one_ne_zero, by simpa using h⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, h1⟩ := hx
    obtain ⟨s, hs, h2⟩ := hy
    refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
    rw [smul_add]
    have e1 : (r * s) • x = s • r • x := by rw [smul_smul, mul_comm]
    have e2 : (r * s) • y = r • s • y := by rw [smul_smul]
    rw [e1, e2]; exact N.add_mem (N.smul_mem _ h1) (N.smul_mem _ h2)
  | smul c x _ hx =>
    obtain ⟨r, hr, h1⟩ := hx
    obtain ⟨s, hs, h2⟩ := Gd.frac c
    refine ⟨s * r, mul_ne_zero hs hr, ?_⟩
    have : (s * r) • c • x = (⟨_, h2⟩ : oF F) • r • x := by
      change (((s * r : oF F) : F)) • c • x = (((s : F) * c)) • ((r : F)) • x
      rw [smul_smul, smul_smul]; congr 1
      simp only [Subring.coe_mul]; ring
    rw [this]; exact N.smul_mem _ h1

theorem lat_bound {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) :
    ∃ r : oF F, r ≠ 0 ∧ ∀ x ∈ M, r • x ∈ N := by
  obtain ⟨S, hS⟩ := hM.1
  choose! f hf hf2 using fun x => smul_mem_lat hN x
  refine ⟨∏ s ∈ S, f s, Finset.prod_ne_zero_iff.2 fun s _ => hf s, fun x hx => ?_⟩
  rw [← hS] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem f h
    rw [hc, mul_comm, mul_smul]; exact N.smul_mem _ (hf2 x)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact N.smul_mem _ hx

theorem finite_latticeQuotient {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) :
    Finite (M ⧸ N.comap M.subtype) := by
  obtain ⟨r, hr, h⟩ := lat_bound hM hN
  have hI : Ideal.span {r} ≠ ⊥ := by simpa using hr
  haveI := Gd.fin _ hI
  haveI : Module.Finite (oF F) M := Module.Finite.iff_fg.2 hM.1
  haveI := Submodule.finite_quotient_smul (M := M) (N := ⊤) (Ideal.span {r}) Module.Finite.fg_top
  have hle : (Ideal.span {r} • ⊤ : Submodule (oF F) M) ≤ N.comap M.subtype := by
    refine Submodule.smul_le.2 fun a ha n _ => ?_
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [Submodule.mem_comap, mul_smul]
    simp only [map_smul, Submodule.subtype_apply]
    exact N.smul_mem _ (h _ n.2)
  exact Finite.of_surjective (Submodule.mapQ _ _ LinearMap.id hle) (by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk x, rfl⟩)

theorem latticeIndex_eq_relIndex₂ (M N : Submodule (oF F) V) : ix M N = N.toAddSubgroup.relIndex M.toAddSubgroup := rfl

theorem latticeIndex_pos₂ {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) : 0 < ix M N := by
  haveI := finite_latticeQuotient hM hN
  exact Nat.card_pos

theorem ix_eq_mul_of_le_of_le {M N P : Submodule (oF F) V} (h1 : P ≤ N) (h2 : N ≤ M) : ix M P = ix N P * ix M N := by
  rw [latticeIndex_eq_relIndex₂, latticeIndex_eq_relIndex₂, latticeIndex_eq_relIndex₂]
  exact (AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2).symm

theorem latticeIndex_inf (M N : Submodule (oF F) V) : ix M (M ⊓ N) = ix M N := by
  have e : (M ⊓ N).toAddSubgroup = M.toAddSubgroup ⊓ N.toAddSubgroup := AddSubgroup.ext fun x => Iff.rfl
  rw [latticeIndex_eq_relIndex₂, latticeIndex_eq_relIndex₂, e]
  exact AddSubgroup.inf_relIndex_left _ _

theorem lat_inf {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) : Lat (F := F) (M ⊓ N) := by
  constructor
  · haveI : Module.Finite (oF F) M := Module.Finite.iff_fg.2 hM.1
    haveI : IsNoetherian (oF F) M := isNoetherian_of_isNoetherianRing_of_finite _ _
    have : (N.comap M.subtype).FG := IsNoetherian.noetherian _
    have h2 := this.map M.subtype
    rwa [Submodule.map_comap_subtype] at h2
  · refine top_le_iff.1 fun x _ => ?_
    obtain ⟨r, hr, h1⟩ := smul_mem_lat hM x
    obtain ⟨s, hs, h2⟩ := smul_mem_lat hN x
    have h3 : (s * r) • x ∈ M ⊓ N := ⟨by rw [mul_smul]; exact M.smul_mem _ h1, by
      rw [mul_comm, mul_smul]; exact N.smul_mem _ h2⟩
    have h4 : (((s * r : oF F) : F)) ≠ 0 := fun e => mul_ne_zero hs hr (Subtype.ext e)
    have h5 : (((s * r : oF F) : F)) • x ∈ Submodule.span F ((M ⊓ N : Submodule (oF F) V) : Set V) :=
      Submodule.subset_span h3
    exact (Submodule.smul_mem_iff _ h4).1 h5

def mp (g : V →ₗ[F] V') (M : Submodule (oF F) V) : Submodule (oF F) V' := M.map (g.restrictScalars (oF F))

theorem ix_mp_linearEquiv (g : V ≃ₗ[F] V') (M N : Submodule (oF F) V) : ix (mp g.toLinearMap M) (mp g.toLinearMap N) = ix M N := by
  rw [latticeIndex_eq_relIndex₂, latticeIndex_eq_relIndex₂]
  have e : ∀ L : Submodule (oF F) V, (mp g.toLinearMap L).toAddSubgroup = L.toAddSubgroup.map g.toLinearMap.toAddMonoidHom := by
    intro L; ext x; simp [mp]
  rw [e, e]
  exact AddSubgroup.relIndex_map_map_of_injective _ _ g.injective

theorem lat_map (g : V ≃ₗ[F] V') {M : Submodule (oF F) V} (hM : Lat (F := F) M) : Lat (F := F) (mp g.toLinearMap M) := by
  refine ⟨hM.1.map _, top_le_iff.1 fun x _ => ?_⟩
  have h1 : g.symm x ∈ Submodule.span F (M : Set V) := by rw [hM.2]; trivial
  have h2 := Submodule.mem_map_of_mem (f := g.toLinearMap) h1
  rw [Submodule.map_span] at h2
  simpa [mp] using h2

section fr
variable [FiniteDimensional F V]

theorem to_basisF {L : Submodule (oF F) V} (hL : Lat (F := F) L) {ι : Type} [Fintype ι] (b : Basis ι (oF F) L) :
    ∃ e : Basis ι F V, ∀ i, e i = (b i : V) := by
  have li : LinearIndependent F (fun i => (b i : V)) := by
    rw [← LinearIndependent.iff_fractionRing (R := oF F)]
    exact b.linearIndependent.map' L.subtype (Submodule.ker_subtype _)
  have sp : ⊤ ≤ Submodule.span F (Set.range fun i => (b i : V)) := by
    rw [← hL.2]
    refine Submodule.span_le.2 fun x hx => ?_
    have : (⟨x, hx⟩ : L) ∈ Submodule.span (oF F) (Set.range b) := by rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := L.subtype) this
    rw [Submodule.map_span] at h2
    have h3 : L.subtype '' Set.range b = Set.range fun i => (b i : V) := by
      rw [← Set.range_comp]; rfl
    rw [h3] at h2
    exact Submodule.span_subset_span (oF F) F _ h2
  exact ⟨Basis.mk li sp, fun i => by simp⟩

theorem span_of_basis {L : Submodule (oF F) V} {ι : Type} (b : Basis ι (oF F) L) :
    L = Sp (Set.range fun i => (b i : V)) := by
  have h := congrArg (Submodule.map L.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  exact h.symm

instance tfL (L : Submodule (oF F) V) : Module.IsTorsionFree (oF F) L := by
  constructor
  intro r hr x y hxy
  have h0 : (r : F) ≠ 0 := fun e => hr.ne_zero (Subtype.ext e)
  have h1 : (r : F) • (x : V) = (r : F) • (y : V) := congrArg Subtype.val hxy
  exact Subtype.ext (smul_right_injective V h0 h1)

theorem finrank_lat {L : Submodule (oF F) V} (hL : Lat (F := F) L) : finrank (oF F) L = finrank F V := by
  haveI : Module.Finite (oF F) L := Module.Finite.iff_fg.2 hL.1
  obtain ⟨e, he⟩ := to_basisF hL (Module.finBasis (oF F) L)
  rw [finrank_eq_card_basis e]; simp

theorem adapted {M N : Submodule (oF F) V} (hM : Lat (F := F) M) (hN : Lat (F := F) N) (h : N ≤ M) :
    ∃ (n : ℕ) (e : Basis (Fin n) F V) (a : Fin n → oF F), (∀ i, a i ≠ 0) ∧ M = Sp (Set.range e) ∧
      N = Sp (Set.range fun i => a i • e i) := by
  haveI : Module.Finite (oF F) M := Module.Finite.iff_fg.2 hM.1
  let N' := N.comap M.subtype
  let er : N' ≃ₗ[oF F] N := Submodule.comapSubtypeEquivOfLe h
  have hr : finrank (oF F) N' = finrank (oF F) M := by
    rw [er.finrank_eq, finrank_lat hN, finrank_lat hM]
  obtain ⟨b', a, ab', hab⟩ := Submodule.exists_smith_normal_form_of_rank_eq (Module.finBasis (oF F) M) hr
  obtain ⟨e, he⟩ := to_basisF hM b'
  refine ⟨_, e, a, fun i hi => ?_, ?_, ?_⟩
  · have := ab'.ne_zero i
    apply this
    apply Subtype.ext
    rw [hab, hi]; simp
  · have h3 : (Set.range e) = Set.range fun i => (b' i : V) := by ext x; simp [he]
    rw [h3]; exact span_of_basis b'
  · have h1 := span_of_basis (ab'.map er)
    rw [h1]; congr 1; ext x
    simp only [Set.mem_range, Basis.map_apply]
    have : ∀ i, ((er (ab' i) : N) : V) = a i • e i := by
      intro i
      have : ((er (ab' i) : N) : V) = ((ab' i : M) : V) := rfl
      rw [this, hab, he]; rfl
    simp only [this]

variable (B : LinearMap.BilinForm F V) 
def bf : V → V → F := fun x y => B x y

theorem mem_perp (M : Submodule (oF F) V) (y : V) : y ∈ perp (bf B) M ↔ ∀ x ∈ M, ‖B x y‖ ≤ 1 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem y h => exact h
    | zero => simp
    | add y z _ _ hy hz =>
      intro x hx
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy x hx) (hz x hx))
    | smul c y _ hy =>
      intro x hx
      have : B x (c • y) = (c : F) * B x y := by
        change B x ((c : F) • y) = _
        rw [map_smul]; rfl
      rw [this, norm_mul]
      exact mul_le_one₀ ((mem_integers_iff_norm_le_one₁₇ _).1 c.2) (norm_nonneg _) (hy x hx)
  · exact fun h => Submodule.subset_span h

theorem perp_anti {M N : Submodule (oF F) V} (h : N ≤ M) : perp (bf B) M ≤ perp (bf B) N := by
  intro y hy
  rw [mem_perp] at hy ⊢
  exact fun x hx => hy x (h hx)

variable {B}

theorem perp_span (hn : ∀ y, (∀ x, B x y = 0) → y = 0) {ι : Type} [Fintype ι] [DecidableEq ι] (e f : ι → V)
    (he : Submodule.span F (Set.range e) = ⊤) (hef : ∀ i j, B (e i) (f j) = if i = j then 1 else 0) :
    perp (bf B) (Sp (Set.range e)) = Sp (Set.range f) := by
  apply le_antisymm
  · intro y hy
    rw [mem_perp] at hy
    have c : ∀ i, ‖B (e i) y‖ ≤ 1 := fun i => hy _ (Submodule.subset_span ⟨i, rfl⟩)
    have h0 : y - ∑ i, B (e i) y • f i = 0 := by
      apply hn
      intro x
      have hx : x ∈ Submodule.span F (Set.range e) := by rw [he]; trivial
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨i, rfl⟩ := h
        rw [map_sub, map_sum]
        simp [hef]
      | zero => simp
      | add x z _ _ hx hz => rw [map_add, LinearMap.add_apply, hx, hz, add_zero]
      | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]
    rw [sub_eq_zero.1 h0]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : B (e i) y • f i = (⟨_, (mem_integers_iff_norm_le_one₁₇ _).2 (c i)⟩ : oF F) • f i := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    show f j ∈ perp (bf B) _
    rw [mem_perp]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      rw [hef]; split_ifs <;> simp
    | zero => simp
    | add x z _ _ hx hz =>
      rw [map_add, LinearMap.add_apply]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hz)
    | smul c x _ hx =>
      have : B (c • x) (f j) = (c : F) * B x (f j) := by
        change B ((c : F) • x) _ = _
        rw [map_smul]; rfl
      rw [this, norm_mul]
      exact mul_le_one₀ ((mem_integers_iff_norm_le_one₁₇ _).1 c.2) (norm_nonneg _) hx
end fr
end UnitaryTraceFormula.SchwartzProductAlgebras
end
end
section
open IsLocalRing
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.QuadraticRootFiniteField
open UnitaryTraceFormula.Fl UnitaryTraceFormula.Fl.FourierQuadraticAlgebra UnitaryTraceFormula.OrbitalIntegralFormula

section
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {A : Type} [Field A] [Algebra F A] [FiniteDimensional F A]

lemma spec_mul (x y : A) : spectralNorm F A (x * y) = spectralNorm F A x * spectralNorm F A y :=
  map_mul (spectralMulAlgNorm F A) x y

lemma unit_iff (x : integralClosure (oF F) A) : IsUnit x ↔ spectralNorm F A (x : A) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : spectralNorm F A ((u : integralClosure (oF F) A) : A) ≤ 1 := int_spec (u : integralClosure (oF F) A).2
    have h2 : spectralNorm F A (((u⁻¹ : (integralClosure (oF F) A)ˣ) : integralClosure (oF F) A) : A) ≤ 1 :=
      int_spec ((u⁻¹ : (integralClosure (oF F) A)ˣ) : integralClosure (oF F) A).2
    have h3 := spec_mul (F := F) ((u : integralClosure (oF F) A) : A)
      (((u⁻¹ : (integralClosure (oF F) A)ˣ) : integralClosure (oF F) A) : A)
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, spectralNorm_one] at h3
    have := mul_le_of_le_one_right (spectralNorm_nonneg (K := F) ((u : integralClosure (oF F) A) : A)) h2
    linarith
  · intro h
    have hx0 : (x : A) ≠ 0 := by
      intro e; rw [e, spectralNorm_zero] at h; exact zero_ne_one h
    have hi : spectralNorm F A ((x : A)⁻¹) ≤ 1 := by
      have := spec_mul (F := F) (x : A) (x : A)⁻¹
      rw [mul_inv_cancel₀ hx0, spectralNorm_one, h, one_mul] at this
      exact this.symm.le
    exact IsUnit.of_mul_eq_one ⟨_, spec_int hi⟩ (Subtype.ext (mul_inv_cancel₀ hx0))

lemma spec_lt' {z : integralClosure (oF F) A} (hz : ¬ IsUnit z) : spectralNorm F A (z : A) < 1 :=
  lt_of_le_of_ne (int_spec z.2) fun e => hz ((unit_iff z).2 e)

lemma add_nu {x y : integralClosure (oF F) A} (hx : ¬ IsUnit x) (hy : ¬ IsUnit y) : ¬ IsUnit (x + y) := by
  intro hu
  have h1 := (unit_iff (x + y)).1 hu
  rw [AddMemClass.coe_add] at h1
  have h2 := isNonarchimedean_spectralNorm (K := F) (L := A) (x : A) (y : A)
  rw [h1] at h2
  exact absurd h2 (not_le.2 (max_lt (spec_lt' hx) (spec_lt' hy)))

lemma loc : IsLocalRing (integralClosure (oF F) A) :=
  IsLocalRing.of_nonunits_add fun x y hx hy => add_nu hx hy

theorem main {q : ℕ} {ϖ a b : F} (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) (hn : ¬ HasQuadraticRoot a b A) : ∃ t : Aˣ, Odd (algebraNormValuation ϖ t) := by
  have hg := UnitaryTraceFormula.SchwartzProductAlgebras.gd hF
  haveI := hg.dvr
  haveI := UnitaryTraceFormula.IntegralClosureIndex.frac hF
  haveI := loc (F := F) (A := A)
  have ub : IsNormUniformizer ϖ := ⟨hF.ne, hF.lt, hF.disc⟩
  obtain ⟨t, e, ht, ⟨u, hu⟩, hef⟩ := ef (oF F) F A (UnitaryTraceFormula.IntegralClosureIndex.pi_irr hF)
  set f := Ideal.inertiaDeg' (maximalIdeal (oF F)) (maximalIdeal (integralClosure (oF F) A)) with hf
  have hu' : algebraMap F A ϖ * ((u : integralClosure (oF F) A) : A) = (t : A) ^ e := congrArg Subtype.val hu
  have hul : spectralNorm F A ((u : integralClosure (oF F) A) : A) = 1 := (unit_iff _).1 u.isUnit
  have hs : ‖ϖ‖ = spectralNorm F A (t : A) ^ e := by
    have h := congrArg (spectralMulAlgNorm F A) hu'
    rw [map_mul, map_pow] at h
    simp only [spectralMulAlgNorm_def] at h
    rw [hul, mul_one, spectralNorm_extends] at h
    exact h
  have ht0 : (t : A) ≠ 0 := fun e0 => ht.ne_zero (Subtype.ext e0)
  have hv : algebraNormValuation ϖ (Units.mk0 (t : A) ht0) = f := normValuation_eq_of_isNormUniformizer ub _ _ (by
    rw [zpow_natCast, Units.val_mk0, ← spec_pow, ← hef, pow_mul, ← hs])
  refine ⟨Units.mk0 (t : A) ht0, ?_⟩
  rw [hv, Int.odd_coe_nat]
  by_contra ho
  have hev := Nat.not_odd_iff_even.1 ho
  apply hn
  haveI := lies (oF F) F A
  haveI : Finite (oF F ⧸ maximalIdeal (oF F)) := hg.fin _ (IsDiscreteValuationRing.not_a_field _)
  haveI : Module.Finite (oF F) (integralClosure (oF F) A) := UnitaryTraceFormula.IntegralClosureIndex.fld_fin (oF F) F A
  have hno : ∀ x : oF F, IsUnit (x ^ 2 - (⟨b, (UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ hF).2 hQ.2.1⟩ : oF F) * x -
      (⟨a, (UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ hF).2 hQ.1⟩ : oF F)) := fun x =>
    UnitaryTraceFormula.Fl.LatticeVolumeRatio.unit_of_norm (hQ.2.2 x ((UnitaryTraceFormula.IntegralClosureIndex.mem_integers_iff_norm_le_one₁₈ hF).1 x.2))
  obtain ⟨r, h1, h2⟩ := res_root hno hev
  have h3 := spec_lt' h1
  have h4 := (unit_iff _).1 h2
  letI nf : NormedField A := spectralNorm.normedField F A
  haveI : IsUltrametricDist A :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  exact newton (K := A) (a := algebraMap F A a) (b := algebraMap F A b) (r0 := (r : A)) h3 le_rfl h4
end
end UnitaryTraceFormula.QuadraticRootFiniteField

namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra

theorem existsNormOddValuation_holds : ExistsNormOddValuation := by
  intro F _ q ϖ a b A _ _ lam ψ hW hA
  obtain ⟨hF, hq, hfd, hred, hnd, hψ⟩ := hW
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field A := hA.toField
  exact UnitaryTraceFormula.QuadraticRootFiniteField.main hF hq

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.FourierIndexRatio
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}
variable {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
variable {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F}

theorem latticeIndex_prod (M₁ N₁ : Submodule (oF F) V) (M₂ N₂ : Submodule (oF F) V') :
    ix (M₁.prod M₂) (N₁.prod N₂) = ix M₁ N₁ * ix M₂ N₂ := by
  let G := M₁.prod M₂
  let c1 : G →ₗ[oF F] M₁ := LinearMap.codRestrict M₁ (LinearMap.fst (oF F) V V' ∘ₗ G.subtype) fun x => x.2.1
  let c2 : G →ₗ[oF F] M₂ := LinearMap.codRestrict M₂ (LinearMap.snd (oF F) V V' ∘ₗ G.subtype) fun x => x.2.2
  let f : G →ₗ[oF F] (M₁ ⧸ N₁.comap M₁.subtype) × (M₂ ⧸ N₂.comap M₂.subtype) :=
    ((N₁.comap M₁.subtype).mkQ ∘ₗ c1).prod ((N₂.comap M₂.subtype).mkQ ∘ₗ c2)
  have hs : Function.Surjective f := by
    rintro ⟨z₁, z₂⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
    exact ⟨⟨(a.1, b.1), a.2, b.2⟩, rfl⟩
  have hk : LinearMap.ker f = (N₁.prod N₂).comap G.subtype := by
    ext x
    rw [LinearMap.mem_ker, show f x = (Submodule.Quotient.mk (c1 x), Submodule.Quotient.mk (c2 x)) from rfl,
      Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    rfl
  unfold ix
  rw [← Nat.card_prod, ← hk]
  exact Nat.card_congr (f.quotKerEquivOfSurjective hs).toEquiv

theorem ratio_sc (h : LF F q ϖ) [FiniteDimensional F A] [IsReduced A] (t : Aˣ) {P : Submodule (oF F) A}
    (hP : Lat (F := F) P) : (ix P (sc t P) : ℝ) / ix (sc t P) P = (q : ℝ) ^ algebraNormValuation ϖ t := by
  have hv : algebraNormValuation ϖ t = chi q P (sc t P) := normValuation_eq_of_norm_eq₂ h (chi_sc h t hP)
  have h1 := latticeIndex_pow h hP (lat_sc h t hP)
  have h2 := latticeIndex_pow h (lat_sc h t hP) hP
  have q1 := one_lt_q h
  have q0 : (q : ℝ) ≠ 0 := by positivity
  have c1 : (ix P (sc t P) : ℝ) = (q : ℝ) ^ Nat.log q (ix P (sc t P)) := by exact_mod_cast h1
  have c2 : (ix (sc t P) P : ℝ) = (q : ℝ) ^ Nat.log q (ix (sc t P) P) := by exact_mod_cast h2
  rw [hv, chi, zpow_sub₀ q0, zpow_natCast, zpow_natCast, ← c1, ← c2]

theorem perp_box (h : LF F q ϖ) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (P Q : Submodule (oF F) A) :
    perp (splitPairing lam) (P.prod Q) = (perp (b0 lam) Q).prod (perp (b0 lam) P) := by
  haveI := h.ultra
  have g0 := good_b0 hnd
  have g1 := LatticeVolumeRatio.good_splitPairing hnd
  ext ⟨u, v⟩
  rw [LatticeVolumeRatio.mem_perp g1]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · show u ∈ perp (b0 lam) Q
      rw [LatticeVolumeRatio.mem_perp g0]
      intro x' hx'
      have := hx (0, x') ⟨P.zero_mem, hx'⟩
      simpa [splitPairing, b0, mul_comm] using this
    · show v ∈ perp (b0 lam) P
      rw [LatticeVolumeRatio.mem_perp g0]
      intro x hx'
      have := hx (x, 0) ⟨hx', Q.zero_mem⟩
      simpa [splitPairing, b0] using this
  · rintro ⟨hu, hv⟩ ⟨x, x'⟩ ⟨hx, hx'⟩
    have hu' : u ∈ perp (b0 lam) Q := hu
    have hv' : v ∈ perp (b0 lam) P := hv
    have e1 := (LatticeVolumeRatio.mem_perp g0).1 hv' x hx
    have e2 := (LatticeVolumeRatio.mem_perp g0).1 hu' x' hx'
    simp only [b0] at e1 e2
    simp only [splitPairing, map_add]
    rw [mul_comm u x']
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 e2)

theorem vol_box (h : LF F q ϖ) [FiniteDimensional F A] [IsReduced A] (t : Aˣ) {P Q : Submodule (oF F) A}
    (hP : Lat (F := F) P) (hQ : Lat (F := F) Q) (hperp : perp (splitPairing lam) (P.prod Q) = (sc t P).prod (sc t Q)) :
    vol (splitPairing lam) (P.prod Q) = (q : ℝ) ^ algebraNormValuation ϖ t := by
  have q1 := one_lt_q h
  have r1 := ratio_sc h t hP
  have r2 := ratio_sc h t hQ
  unfold vol
  rw [hperp, latticeIndex_prod, latticeIndex_prod]
  push_cast
  rw [mul_div_mul_comm, r1, r2]
  exact Real.sqrt_mul_self (by positivity)

theorem rep_ex (h : LF F q ϖ) {U E : Submodule (oF F) V} (hU : Lat (F := F) U) (hE : Lat (F := F) E) :
    ∃ T, LatticeQuotientRepresentatives.Rep U E T := by
  haveI := h.ultra
  haveI := LatticeVolumeRatio.fin_quot h hU hE
  haveI := Fintype.ofFinite (U ⧸ E.comap U.subtype)
  refine LatticeQuotientRepresentatives.rep_of_cover (C := Finset.univ.image fun c : U ⧸ E.comap U.subtype => ((Quotient.out c : U) : V)) ?_ ?_
  · intro c hc
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hc
    exact (Quotient.out d).2
  · intro x hx
    let c : U ⧸ E.comap U.subtype := Submodule.Quotient.mk ⟨x, hx⟩
    refine ⟨_, Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
    have e1 : (Submodule.Quotient.mk (Quotient.out c) : U ⧸ E.comap U.subtype) = Submodule.Quotient.mk ⟨x, hx⟩ :=
      Quotient.out_eq c
    have e2 : Quotient.out c - (⟨x, hx⟩ : U) ∈ E.comap U.subtype := (Submodule.Quotient.eq _).1 e1
    have e3 : ((Quotient.out c : U) : V) - x ∈ E := e2
    have e4 := E.neg_mem e3
    rwa [neg_sub] at e4

section
variable [IsUltrametricDist F] [FiniteDimensional F V] {β : V → V → F}

theorem four_sum (h : LF F q ϖ) (hb : LatticeVolumeRatio.Good β) (hψ : HasUnitConductor₂ ϖ ψ) {ι : Type} (T : Finset ι) (f : ι → V → ℂ)
    (hs : ∀ i ∈ T, IsSchwartzBruhat₄ (F := F) (f i)) :
    IsSchwartzBruhat₄ (F := F) (fun v => ∑ i ∈ T, f i v) ∧ ∀ y, four β ψ (fun v => ∑ i ∈ T, f i v) y = ∑ i ∈ T, four β ψ (f i) y := by
  induction T using Finset.induction_on with
  | empty =>
    have hl : ∃ M₀ : Submodule (oF F) V, Lat (F := F) M₀ := ⟨_, lat_box h (Module.finBasis F V) 0⟩
    obtain ⟨M₀, hM₀⟩ := hl
    have h0 : IsSchwartzBruhat₄ (F := F) (fun x : V => (0 : ℂ) * (if x ∈ M₀ then (1 : ℂ) else 0)) := LatticeVolumeRatio.isSchwartzBruhat_smul 0 (schwartzBruhat_indicator_lattice hM₀)
    simp only [zero_mul] at h0
    simp only [Finset.sum_empty]
    refine ⟨h0, fun y => ?_⟩
    have := LatticeVolumeRatio.four_smul (β := β) h hb hψ 0 (schwartzBruhat_indicator_lattice hM₀) y
    simpa using this
  | insert i T hi ih =>
    obtain ⟨i1, i2⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have s1 := hs i (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert hi]
    refine ⟨LatticeVolumeRatio.isSchwartzBruhat_add s1 i1 h, fun y => ?_⟩
    rw [LatticeVolumeRatio.four_add h hb hψ s1 i1, i2]
end

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.FourierIndexRatio
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex FourierIndexRatio

variable {F : Type} [NormedField F] [IsUltrametricDist F] {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {β β' : V → V → F}

lemma fourier_zero_eq_latticeIntegral (hb : LatticeVolumeRatio.Good β) (Φ : V → ℂ) : four β ψ Φ 0 = sint β Φ := by
  unfold four
  simp [hb.zero_r]

lemma latticeIntegral_twist (h : LF F q ϖ) (hb : LatticeVolumeRatio.Good β) (hψ : HasUnitConductor₂ ϖ ψ) {Φ : V → ℂ} (hS : IsSchwartzBruhat₄ (F := F) Φ) (a : V) {κ : ℂ}
    (hκ : κ ≠ 1) (ht : ∀ x, Φ (x + a) = κ * Φ x) : sint β Φ = 0 := by
  have e1 := LatticeVolumeRatio.schwartzIntegral_translate h hb hψ hS a
  have e2 : (fun v => Φ (v + a)) = fun v => κ * Φ v := funext ht
  rw [e2, LatticeVolumeRatio.schwartzIntegral_smul h hb hψ κ hS] at e1
  have : (κ - 1) * sint β Φ = 0 := by rw [sub_mul, e1]; ring
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hκ
  · exact h1

def Coc (β' : V → V → F) (ψ : AddChar F ℂ) (M : Submodule (oF F) V) (e : V → ℂ) : Prop :=
  ∀ x, ∀ m ∈ M, e (x + m) = e x * ψ (β' x m)

def IsTranslationStable (M : Submodule (oF F) V) (S : V → Prop) : Prop := ∀ x, ∀ m ∈ M, (S (x + m) ↔ S x)

def cs (S : V → Prop) (M : Submodule (oF F) V) (t x : V) : Prop := S x ∧ x - t ∈ M

theorem schwartzBruhat_twist (h : LF F q ϖ) (hb' : LatticeVolumeRatio.Good β') (hψ : HasUnitConductor₂ ϖ ψ) {M W : Submodule (oF F) V} (hM : Lat (F := F) M)
    (hW : Lat (F := F) W) {e : V → ℂ} (he : Coc β' ψ M e) {S : V → Prop} (hS : IsTranslationStable M S) (hSW : ∀ x, S x → x ∈ W) :
    IsSchwartzBruhat₄ (F := F) (fun x => if S x then e x else 0) := by
  refine ⟨M ⊓ perp β' W ⊓ W, W, LatticeVolumeRatio.lat_inf h (LatticeVolumeRatio.lat_inf h hM (LatticeVolumeRatio.lat_perp h hb' hW)) hW, hW, inf_le_right, ?_, ?_⟩
  · intro x m hm
    have hm1 : m ∈ M := hm.1.1
    have hm2 : m ∈ perp β' W := hm.1.2
    beta_reduce
    by_cases hx : S x
    · rw [if_pos hx, if_pos ((hS x m hm1).2 hx), he x m hm1, hψ.1 _ ((LatticeVolumeRatio.mem_perp hb').1 hm2 x (hSW x hx)), mul_one]
    · rw [if_neg hx, if_neg (fun c => hx ((hS x m hm1).1 c))]
  · intro x hx
    beta_reduce
    rw [if_neg (fun c => hx (hSW x c))]

theorem coset_van (h : LF F q ϖ) (hb : LatticeVolumeRatio.Good β) (hb' : LatticeVolumeRatio.Good β') (hψ : HasUnitConductor₂ ϖ ψ) {M W : Submodule (oF F) V}
    (hM : Lat (F := F) M) (hW : Lat (F := F) W) (hMM : M ≤ perp β' M) {e : V → ℂ} (he : Coc β' ψ M e) {S : V → Prop}
    (hS : IsTranslationStable M S) (hSW : ∀ x, S x → x ∈ W) (hSN : ∀ x, S x → x ∉ perp β' M) (t : V) :
    sint β (fun x => if cs S M t x then e x else 0) = 0 := by
  have hS' : IsTranslationStable M (cs S M t) := by
    intro x m hm
    have e1 : x + m - t = (x - t) + m := by abel
    show (S (x + m) ∧ x + m - t ∈ M) ↔ (S x ∧ x - t ∈ M)
    rw [hS x m hm, e1, M.add_mem_iff_left hm]
  have hsch := schwartzBruhat_twist h hb' hψ hM hW he hS' (fun x hx => hSW x hx.1)
  by_cases hz : ∃ z, S z ∧ z - t ∈ M
  · obtain ⟨z, hz1, hz2⟩ := hz
    obtain ⟨m, hm, hne⟩ := LatticeVolumeRatio.exists_char_ne h hb' hψ (hSN z hz1)
    refine latticeIntegral_twist h hb hψ hsch m (κ := ψ (β' m z)) hne ?_
    intro x
    beta_reduce
    by_cases hx : cs S M t x
    · rw [if_pos hx, if_pos ((hS' x m hm).2 hx), he x m hm]
      have hxz : x - z ∈ M := by
        have : x - z = (x - t) - (z - t) := by abel
        rw [this]; exact M.sub_mem hx.2 hz2
      have e2 : β' x m = β' m z + β' (x - z) m := by
        rw [hb'.sub_l, hb'.symm m z]; ring
      rw [e2, AddChar.map_add_eq_mul, hψ.1 _ ((LatticeVolumeRatio.mem_perp hb').1 (hMM hm) _ hxz), mul_one, mul_comm]
    · rw [if_neg hx, if_neg (fun c => hx ((hS' x m hm).1 c)), mul_zero]
  · have e0 : (fun x => if cs S M t x then e x else 0) = fun x => (0 : ℂ) * (if cs S M t x then e x else 0) := by
      funext x
      rw [if_neg (show ¬ cs S M t x from fun c => hz ⟨x, c⟩), zero_mul]
    rw [e0, LatticeVolumeRatio.schwartzIntegral_smul h hb hψ 0 hsch, zero_mul]

theorem tw_van (h : LF F q ϖ) (hb : LatticeVolumeRatio.Good β) (hb' : LatticeVolumeRatio.Good β') (hψ : HasUnitConductor₂ ϖ ψ) {M W : Submodule (oF F) V}
    (hM : Lat (F := F) M) (hW : Lat (F := F) W) (hMM : M ≤ perp β' M) {e : V → ℂ} (he : Coc β' ψ M e) {S : V → Prop}
    (hS : IsTranslationStable M S) (hSW : ∀ x, S x → x ∈ W) (hSN : ∀ x, S x → x ∉ perp β' M) :
    sint β (fun x => if S x then e x else 0) = 0 := by
  obtain ⟨T, hT⟩ := rep_ex h hW hM
  have hS' : ∀ t : V, IsTranslationStable M (cs S M t) := by
    intro t x m hm
    have e1 : x + m - t = (x - t) + m := by abel
    show (S (x + m) ∧ x + m - t ∈ M) ↔ (S x ∧ x - t ∈ M)
    rw [hS x m hm, e1, M.add_mem_iff_left hm]
  have hsch : ∀ t ∈ T, IsSchwartzBruhat₄ (F := F) (fun x => if cs S M t x then e x else 0) := fun t _ =>
    schwartzBruhat_twist h hb' hψ hM hW he (hS' t) (fun x hx => hSW x hx.1)
  have e0 : (fun x => if S x then e x else 0) = fun x => ∑ t ∈ T, (if cs S M t x then e x else 0) := by
    funext x
    by_cases hx : S x
    · obtain ⟨t, ht, hxt⟩ := hT.2.1 x (hSW x hx)
      rw [if_pos hx, Finset.sum_eq_single t, if_pos ⟨hx, hxt⟩]
      · intro t' ht' hne
        rw [if_neg]
        rintro ⟨-, c⟩
        apply hne
        apply hT.2.2 _ ht' _ ht
        have : t' - t = (x - t) - (x - t') := by abel
        rw [this]; exact M.sub_mem hxt c
      · intro c; exact absurd ht c
    · rw [if_neg hx]
      symm
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg (fun c => hx c.1)]
  rw [e0, ← fourier_zero_eq_latticeIntegral (ψ := ψ) hb, (four_sum h hb hψ T _ hsch).2 0]
  apply Finset.sum_eq_zero
  intro t _
  rw [fourier_zero_eq_latticeIntegral hb]
  exact coset_van h hb hb' hψ hM hW hMM he hS hSW hSN t

lemma latticeIntegral_indicator (h : LF F q ϖ) (hb : LatticeVolumeRatio.Good β) (hψ : HasUnitConductor₂ ϖ ψ) {M : Submodule (oF F) V} (hM : Lat (F := F) M) :
    sint β (fun x => if x ∈ M then (1 : ℂ) else 0) = vol β M := by
  have := LatticeVolumeRatio.schwartzIntegral_character_on_coset h hb hψ hM 0 0
  have e : LatticeVolumeRatio.bas β ψ 0 M 0 = fun x => if x ∈ M then (1 : ℂ) else 0 := by
    funext v
    simp [LatticeVolumeRatio.bas, hb.zero_r]
  rw [e] at this
  rw [this, if_pos (Submodule.zero_mem _)]
  simp [hb.zero_r]

lemma latticeIntegral_representatives (h : LF F q ϖ) (hb : LatticeVolumeRatio.Good β) (hψ : HasUnitConductor₂ ϖ ψ) {M N : Submodule (oF F) V} (hM : Lat (F := F) M)
    {T : Finset V} (hT : LatticeQuotientRepresentatives.Rep N M T) {Φ : V → ℂ} (hP : LatticeVolumeRatio.Per M Φ) (hS : IsSchwartzBruhat₄ (F := F) Φ)
    (hz : ∀ x, x ∉ N → Φ x = 0) : sint β Φ = vol β M * ∑ t ∈ T, Φ t := by
  rw [LatticeVolumeRatio.schwartzIntegral_eq_of_periodic h hb hψ hM hP hS]
  congr 1
  exact LatticeQuotientRepresentatives.finsum_quot hT hP hz

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.NormFormValuation
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.FourierIndexRatio
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
variable {F : Type} [NormedField F] {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}
variable {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F}

def gf (lam : A →ₗ[F] F) (ψ : AddChar F ℂ) (U W : Submodule (oF F) A) (τ : A) (z : A × A) : ℂ :=
  if z.1 ∈ U ∧ z.2 ∈ W then ψ (lam (τ * z.1 * z.2)) else 0

theorem mem_E {τ : Aˣ} {D : Submodule (oF F) A} {y : A} : y ∈ sc τ⁻¹ D ↔ (τ : A) * y ∈ D := by
  rw [mem_sc, inv_inv]

theorem pair_E (h : LF F q ϖ) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) {τ : Aˣ} {W : Submodule (oF F) A} {e w : A}
    (he : e ∈ sc τ⁻¹ (perp (b0 lam) W)) (hw : w ∈ W) : ‖lam ((τ : A) * e * w)‖ ≤ 1 := by
  haveI := h.ultra
  have := (LatticeVolumeRatio.mem_perp (good_b0 hnd)).1 (mem_E.1 he) w hw
  simp only [b0] at this
  rwa [mul_comm w] at this

theorem perp_auxLattice (h : LF F q ϖ) [FiniteDimensional F A] (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (τ : Aˣ)
    {W : Submodule (oF F) A} (hW : Lat (F := F) W) :
    perp (splitPairing lam) ((sc τ⁻¹ (perp (b0 lam) W)).prod W) = (perp (b0 lam) W).prod (sc τ W) := by
  haveI := h.ultra
  rw [perp_box h hnd, perp_sc h hnd, inv_inv, LatticeVolumeRatio.perp_perp h (good_b0 hnd) hW]

theorem gf_eq_sum_bas (h : LF F q ϖ) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (hψ : HasUnitConductor₂ ϖ ψ) (τ : Aˣ)
    {U W : Submodule (oF F) A} (hreg : sc τ⁻¹ (perp (b0 lam) W) ≤ U) {T : Finset A}
    (hT : LatticeQuotientRepresentatives.Rep U (sc τ⁻¹ (perp (b0 lam) W)) T) :
    gf lam ψ U W τ = fun p => ∑ t ∈ T,
      LatticeVolumeRatio.bas (splitPairing lam) ψ (t, 0) ((sc τ⁻¹ (perp (b0 lam) W)).prod W) ((τ : A) * t, 0) p := by
  haveI := h.ultra
  funext p
  set E := sc τ⁻¹ (perp (b0 lam) W) with hEdef
  unfold gf
  by_cases hp : p.1 ∈ U ∧ p.2 ∈ W
  · rw [if_pos hp]
    obtain ⟨t0, ht0, e0⟩ := hT.2.1 p.1 hp.1
    rw [Finset.sum_eq_single t0]
    · have hm : p - (t0, 0) ∈ E.prod W := ⟨e0, by simpa using hp.2⟩
      unfold LatticeVolumeRatio.bas
      rw [if_pos hm]
      apply LatticeVolumeRatio.psi_eq_of_sub
      apply hψ.1
      have e : lam ((τ : A) * p.1 * p.2) - splitPairing lam p ((τ : A) * t0, 0) = lam ((τ : A) * (p.1 - t0) * p.2) := by
        simp only [splitPairing, ← map_sub]
        congr 1
        ring
      rw [e]
      exact pair_E h hnd e0 hp.2
    · intro t ht hne
      unfold LatticeVolumeRatio.bas
      rw [if_neg]
      intro hm
      apply hne
      have e1 : p.1 - t ∈ E := hm.1
      have e2 := E.sub_mem e0 e1
      rw [sub_sub_sub_cancel_left] at e2
      exact hT.2.2 t ht t0 ht0 e2
    · intro hn
      exact absurd ht0 hn
  · rw [if_neg hp]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    unfold LatticeVolumeRatio.bas
    rw [if_neg]
    intro hm
    apply hp
    have e1 : p.1 - t ∈ E := hm.1
    have e2 : p.2 - 0 ∈ W := hm.2
    have e3 := U.add_mem (hreg e1) (hT.1 t ht)
    rw [sub_add_cancel] at e3
    exact ⟨e3, by simpa using e2⟩

theorem sum_eval (h : LF F q ϖ) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (hψ : HasUnitConductor₂ ϖ ψ) (τ : Aˣ)
    {U W : Submodule (oF F) A} (hreg : sc τ⁻¹ (perp (b0 lam) W) ≤ U) {T : Finset A}
    (hT : LatticeQuotientRepresentatives.Rep U (sc τ⁻¹ (perp (b0 lam) W)) T) (z : A × A) :
    ∑ t ∈ T, (if z.1 + (τ : A) * t ∈ perp (b0 lam) W ∧ z.2 ∈ sc τ W then ψ (lam (t * z.2)) else 0) =
      gf lam ψ (sc τ U) (sc τ W) ((-τ⁻¹ : Aˣ) : A) z := by
  haveI := h.ultra
  set D := perp (b0 lam) W with hDdef
  set c : A := ((τ⁻¹ : Aˣ) : A) with hcdef
  have hc : (τ : A) * c = 1 := Units.mul_inv τ
  unfold gf
  by_cases hz : z.1 ∈ sc τ U ∧ z.2 ∈ sc τ W
  · rw [if_pos hz]
    have hx : -(c * z.1) ∈ U := U.neg_mem (mem_sc.1 hz.1)
    obtain ⟨t0, ht0, e0⟩ := hT.2.1 _ hx
    have key : ∀ t, z.1 + (τ : A) * t ∈ D ↔ -(c * z.1) - t ∈ sc τ⁻¹ D := by
      intro t
      rw [mem_E, ← D.neg_mem_iff (x := (τ : A) * (-(c * z.1) - t))]
      have e : -((τ : A) * (-(c * z.1) - t)) = z.1 + (τ : A) * t := by linear_combination z.1 * hc
      rw [e]
    rw [Finset.sum_eq_single t0]
    · rw [if_pos ⟨(key t0).2 e0, hz.2⟩]
      have hw : c * z.2 ∈ W := mem_sc.1 hz.2
      refine (LatticeVolumeRatio.psi_eq_of_sub (hψ.1 _ ?_)).symm
      have e : lam (((-τ⁻¹ : Aˣ) : A) * z.1 * z.2) - lam (t0 * z.2) = lam ((τ : A) * (-(c * z.1) - t0) * (c * z.2)) := by
        rw [← map_sub]
        congr 1
        rw [Units.val_neg, ← hcdef]
        linear_combination (c * z.1 + t0) * z.2 * hc
      rw [e]
      exact pair_E h hnd e0 hw
    · intro t ht hne
      rw [if_neg]
      rintro ⟨a1, -⟩
      apply hne
      have e1 := (key t).1 a1
      have e2 := (sc τ⁻¹ D).sub_mem e0 e1
      rw [sub_sub_sub_cancel_left] at e2
      exact hT.2.2 t ht t0 ht0 e2
    · intro hn
      exact absurd ht0 hn
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg]
    rintro ⟨a1, a2⟩
    apply hz
    refine ⟨?_, a2⟩
    have e : (τ : A) * (c * z.1 + t) = z.1 + (τ : A) * t := by linear_combination z.1 * hc
    have e1 : c * z.1 + t ∈ sc τ⁻¹ D := by rw [mem_E, e]; exact a1
    have e2 := U.sub_mem (hreg e1) (hT.1 t ht)
    rw [add_sub_cancel_right] at e2
    exact mem_sc.2 e2

theorem fourier_latticeFunction (h : LF F q ϖ) [FiniteDimensional F A] (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (hψ : HasUnitConductor₂ ϖ ψ)
    (τ : Aˣ) {U W : Submodule (oF F) A} (hU : Lat (F := F) U) (hW : Lat (F := F) W)
    (hreg : sc τ⁻¹ (perp (b0 lam) W) ≤ U) :
    four (splitPairing lam) ψ (gf lam ψ U W τ) = fun z =>
      (vol (splitPairing lam) ((sc τ⁻¹ (perp (b0 lam) W)).prod W) : ℂ) * gf lam ψ (sc τ U) (sc τ W) ((-τ⁻¹ : Aˣ) : A) z := by
  haveI := h.ultra
  have g0 := good_b0 hnd
  have g1 := LatticeVolumeRatio.good_splitPairing hnd
  have hD : Lat (F := F) (perp (b0 lam) W) := LatticeVolumeRatio.lat_perp h g0 hW
  have hE := lat_sc h τ⁻¹ hD
  have hM := lat_prod h hE hW
  obtain ⟨T, hT⟩ := rep_ex h hU hE
  rw [gf_eq_sum_bas h hnd hψ τ hreg hT]
  have hf := (four_sum h g1 hψ T (fun t => LatticeVolumeRatio.bas (splitPairing lam) ψ (t, 0) ((sc τ⁻¹ (perp (b0 lam) W)).prod W) ((τ : A) * t, 0))
    fun t _ => LatticeVolumeRatio.schwartz_bas h g1 hψ hM _ _).2
  funext z
  rw [hf z, ← sum_eval h hnd hψ τ hreg hT z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LatticeVolumeRatio.four_bas h g1 hψ hM]
  have e0 : splitPairing lam (t, 0) ((τ : A) * t, 0) = 0 := by simp [splitPairing]
  rw [e0, AddChar.map_zero_eq_one, mul_one]
  unfold LatticeVolumeRatio.bas
  rw [perp_auxLattice h hnd τ hW]
  have e1 : splitPairing lam z (t, 0) = lam (t * z.2) := by simp [splitPairing]
  have e2 : z - -((τ : A) * t, (0 : A)) ∈ (perp (b0 lam) W).prod (sc τ W) ↔
      z.1 + (τ : A) * t ∈ perp (b0 lam) W ∧ z.2 ∈ sc τ W := by
    rw [Submodule.mem_prod]
    simp
  simp only [e1, e2]

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra.FourierIndexRatio
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex FourierIndexRatio

theorem pg1 : PG1 := by
  unfold PG1 AllF
  intro F _ q ϖ a b A _ _ lam ψ hWG hfield u v τ hreg
  obtain ⟨h, hq, hfd, hred, hnd, hψ⟩ := hWG
  haveI := hfd
  haveI := hred
  haveI := h.ultra
  have hO := isLattice_integralClosureLattice (E := A) h
  have hU := lat_sc h u hO
  have hV := lat_sc h v hO
  have g0 := good_b0 hnd
  have e1 : ∀ (u' v' : Aˣ) (s : Aˣ), gb lam ψ u' v' s = gf lam ψ (sc u' (IntegralClosureLattice F A)) (sc v' (IntegralClosureLattice F A)) (s : A) := by
    intro u' v' s
    funext z
    rfl
  have hr : sc τ⁻¹ (perp (b0 lam) (sc v (IntegralClosureLattice F A))) ≤ sc u (IntegralClosureLattice F A) := by
    intro y hy
    have hy' := (LatticeVolumeRatio.mem_perp g0).1 (mem_E.1 hy)
    have := hreg ((τ : A) * y) fun x hx => by
      have := hy' ((v : A) * x) (by rw [mem_sc, Units.inv_mul_cancel_left]; exact hx)
      simpa [b0] using this
    have e : (((τ * u)⁻¹ : Aˣ) : A) * ((τ : A) * y) = ((u⁻¹ : Aˣ) : A) * y := by
      rw [mul_inv_rev, Units.val_mul, mul_assoc, ← mul_assoc _ (τ : A) y]
      simp
    rw [e] at this
    exact this
  have hD : Lat (F := F) (perp (b0 lam) (sc v (IntegralClosureLattice F A))) := LatticeVolumeRatio.lat_perp h g0 hV
  have hvol : vol (splitPairing lam) ((sc τ⁻¹ (perp (b0 lam) (sc v (IntegralClosureLattice F A)))).prod (sc v (IntegralClosureLattice F A))) = (q : ℝ) ^ algebraNormValuation ϖ τ := by
    refine vol_box h τ (lat_sc h τ⁻¹ hD) hV ?_
    rw [perp_auxLattice h hnd τ hV, sc_sc_inv]
  rw [e1, fourier_latticeFunction h hnd hψ τ hU hV hr, hvol]
  funext z
  rw [e1, sc_mul, sc_mul]
  push_cast
  rfl

end UnitaryTraceFormula.Fl.FourierQuadraticAlgebra
end
end
