import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.DoubleCosets
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.LFunctions.Unfolding.FourierExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.WhittakerContinuity
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.L
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem UnipotentRadical.mono' {A ι : Type} [CommRing A] [DecidableEq ι] {wt wt' : ι → ℤ} {g : Matrix ι ι A} (h : Rad wt g)
    (hw : ∀ a b, wt' a ≤ wt' b → wt a ≤ wt b) : Rad wt' g := fun a b e => h a b (hw a b e)
theorem adelicRadical_mono {wt wt' : Fin n ⊕ Fin n → ℤ} (hw : ∀ a b, wt' a ≤ wt' b → wt a ≤ wt b) :
    adelicUnipotentRadicalSp (F := F) S0 wt ≤ adelicUnipotentRadicalSp S0 wt' := fun _ h =>
  let ⟨a, b, c⟩ := mem_adelicRadicalSp_iff.1 h
  mem_adelicRadicalSp_iff.2 ⟨fun w => UnipotentRadical.mono' (a w) hw, fun w => UnipotentRadical.mono' (b w) hw, UnipotentRadical.mono' c hw⟩
theorem adelicRadicalGL_mono {wt wt' : Fin n → ℤ} (hw : ∀ a b, wt' a ≤ wt' b → wt a ≤ wt b) :
    adelicUnipotentRadicalGL F S0 (Fin n) wt ≤ adelicUnipotentRadicalGL F S0 (Fin n) wt' := fun _ h =>
  mem_adelicRadicalGL_iff.2 ⟨UnipotentRadical.mono' (mem_adelicRadicalGL_iff.1 h).1 hw, UnipotentRadical.mono' (mem_adelicRadicalGL_iff.1 h).2 hw⟩
theorem RR_ext_evR_evS {x y : RR F S0} (h : ∀ w, evR w x = evR w y) (h' : ∀ v, evS v x = evS v y) : x = y :=
  Prod.ext (funext h) (funext h')
theorem levi_mem_adelicRadical_iff {l : Fin n → ℤ} {a : AdelicGL F S0 (Fin n)} : mA a ∈ adelicUnipotentRadicalSp S0 (wl l) ↔ a ∈ adelicUnipotentRadicalGL F S0 (Fin n) l := by
  rw [mem_adelicRadicalSp_iff_unipotentRadicalSp, mem_adelicRadicalGL_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun i j e => RR_ext_evR_evS (fun w => ?_) fun w => ?_, mS_mem_unipotentRadicalSp_iff_rad.1 h3⟩,
    fun ⟨h1, h2⟩ => ⟨fun w => mS_mem_unipotentRadicalSp_iff_rad.2 (h1.map _), fun w => mS_mem_unipotentRadicalSp_iff_rad.2 (h1.map _), mS_mem_unipotentRadicalSp_iff_rad.2 h2⟩⟩
  · refine (mS_mem_unipotentRadicalSp_iff_rad.1 (h1 w) i j e).trans ?_
    simp [one_apply, apply_ite (evR w)]
  · refine (mS_mem_unipotentRadicalSp_iff_rad.1 (h2 w) i j e).trans ?_
    simp [one_apply, apply_ite (evS w)]
theorem mem_adelicRadical_iff_rational_conj_mem {l l' : Fin n → ℤ} {g : Sp n F} (h : Fil (wl l') (wl l) g.val) (x : GA F S0 n) :
    x ∈ adelicUnipotentRadicalSp S0 (wl l) ↔ ιG S0 g * x * (ιG S0 g)⁻¹ ∈ adelicUnipotentRadicalSp S0 (wl l') := by
  rw [mem_adelicRadicalSp_iff_unipotentRadicalSp, mem_adelicRadicalSp_iff_unipotentRadicalSp]
  exact and_congr (forall_congr' fun w => Fil.conj_iff (g := spMap (re w) g) (h.map _) _)
    (and_congr (forall_congr' fun v => Fil.conj_iff (g := spMap (toV v.1) g) (h.map _) _)
      (Fil.conj_iff (g := spMap (toFiniteAdelesAway F S0) g) (h.map _) _))
def m0 (c : Fin n) : Fin n → ℤ := fun a => if a ≤ c then 1 else 0
def m1 (c : Fin n) : Fin n → ℤ := fun a => m0 c a + 1
theorem m0_bd (c a : Fin n) : 0 ≤ m0 c a ∧ m0 c a ≤ 1 := by unfold m0; split_ifs <;> simp
theorem U_le (c : Fin n) : adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n n) ≤ adelicUnipotentRadicalSp S0 (wl (m1 c)) := adelicRadical_mono (by
  rintro (a | a) (b | b) h <;> simp [maximalParabolicWeight, wl, m1] at h ⊢
  have := m0_bd c a; have := m0_bd c b; omega)
theorem dec {c : Fin n} {v : GA F S0 n} (h : v ∈ adelicUnipotentRadicalSp S0 (wl (m1 c))) :
    ∃ r ∈ adelicUnipotentRadicalGL F S0 (Fin n) (m0 c), ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), v = mA r * u := by
  obtain ⟨a, -, u, hu, rfl⟩ := E6.exists_borelRadical_decomposition (adelicRadical_mono (wt' := wtB n) (by
    rintro (a | a) (b | b) h <;> have := a.2 <;> have := b.2 <;>
      simp only [wtB, wl, m1, m0, Sum.elim_inl, Sum.elim_inr, Fin.le_def] at h ⊢ <;> split_ifs <;> omega) h)
  exact ⟨a, adelicRadicalGL_mono (fun a b h => by simpa [m1] using h)
    (levi_mem_adelicRadical_iff.1 ((Subgroup.mul_mem_cancel_right _ (U_le c hu)).1 h)), u, hu, rfl⟩
theorem rad_comm {A : Type} [CommRing A] {c : Fin n} {x y : Matrix (Fin n) (Fin n) A} (hx : Rad (m0 c) x)
    (hy : Rad (m0 c) y) : x * y = y * x := by
  have k : ∀ {x y : Matrix (Fin n) (Fin n) A}, Rad (m0 c) x → Rad (m0 c) y → (x - 1) * (y - 1) = 0 := by
    intro x y hx hy
    ext a b
    rw [mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := m0_bd c a; have := m0_bd c b; have := m0_bd c k
    by_cases h : m0 c a ≤ m0 c k
    · simp [hx a k h]
    · simp [hy k b (by omega)]
  have h1 := k hx hy
  have h2 := k hy hx
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, sub_sub, sub_eq_zero] at h1 h2
  rw [h1, h2]; abel
theorem adelicRadicalGL_mul_comm {c : Fin n} {x y : AdelicGL F S0 (Fin n)} (hx : x ∈ adelicUnipotentRadicalGL F S0 (Fin n) (m0 c))
    (hy : y ∈ adelicUnipotentRadicalGL F S0 (Fin n) (m0 c)) : x * y = y * x :=
  Prod.ext (Units.ext (rad_comm (mem_adelicRadicalGL_iff.1 hx).1 (mem_adelicRadicalGL_iff.1 hy).1))
    (Units.ext (rad_comm (mem_adelicRadicalGL_iff.1 hx).2 (mem_adelicRadicalGL_iff.1 hy).2))
theorem adelicRadicalGL_cocompact (wt : Fin n → ℤ) : ∃ K : Set (AdelicGL F S0 (Fin n)), IsCompact K ∧ ∀ u ∈ adelicUnipotentRadicalGL F S0 (Fin n) wt,
    ∃ γ : GL (Fin n) F, rationalToAdelicGL₃ γ ∈ adelicUnipotentRadicalGL F S0 (Fin n) wt ∧ rationalToAdelicGL₃ γ * u ∈ K := by
  obtain ⟨C, c1, c0, c2, c3⟩ := WhittakerFunctionals.cocompact_A (F := F) (S0 := S0)
  obtain ⟨K1, k1, l1⟩ := WhittakerFunctionals.cpt_GL (ι := Fin n) (c1.image continuous_fst)
  obtain ⟨K2, k2, l2⟩ := WhittakerFunctionals.cpt_GL (ι := Fin n) (c1.image continuous_snd)
  refine ⟨_, k1.prod k2, fun u hu => ?_⟩
  obtain ⟨r1, r2⟩ := mem_adelicRadicalGL_iff.1 hu
  let g : Matrix (Fin n) (Fin n) (RR F S0 × Af F S0) := fun a b => (u.1.val a b, u.2.val a b)
  have rg : Rad wt g := fun a b h => by
    simp only [g, r1 a b h, r2 a b h]; by_cases e : a = b <;> simp [one_apply, e]
  obtain ⟨γ, h1, h2⟩ := WhittakerFunctionals.rad_reduce (WhittakerFunctionals.toA F S0) c3 wt rg (∑ a, ∑ b, (wt a - wt b).toNat)
  have hall : ∀ a b, (γ.map (WhittakerFunctionals.toA F S0) * g) a b ∈ C := fun a b => by
    by_cases h : wt b < wt a
    · refine h2 a b h ((Int.self_le_toNat _).trans (Int.ofNat_le.2 ?_))
      exact (Finset.single_le_sum (f := fun b => (wt a - wt b).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, (wt a - wt b).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    · rw [((h1.map _).mul rg) a b (not_lt.1 h), one_apply]; split_ifs <;> assumption
  let γ' : GL (Fin n) F := GeneralLinearGroup.mkOfDetNeZero γ (by rw [h1.det]; exact one_ne_zero)
  have m : rationalToAdelicGL₃ γ' ∈ adelicUnipotentRadicalGL F S0 (Fin n) wt := mem_adelicRadicalGL_iff.2 ⟨h1.map _, h1.map _⟩
  obtain ⟨t1, t2⟩ := mem_adelicRadicalGL_iff.1 ((adelicUnipotentRadicalGL F S0 (Fin n) wt).mul_mem m hu)
  refine ⟨γ', m, l1 _ t1.det fun a b => ⟨_, hall a b, ?_⟩, l2 _ t2.det fun a b => ⟨_, hall a b, ?_⟩⟩
  · rw [mul_apply, Prod.fst_sum]; rfl
  · rw [mul_apply, Prod.snd_sum]; rfl
theorem U_cocpt : ∃ K : Set (GA F S0 n), IsCompact K ∧ ∀ l, ∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), u ∈ adelicUnipotentRadicalSp S0 (wl l) →
    ∃ β, nS β ∈ unipotentRadicalSp (wl l) F ∧ ιG S0 (nS β) * u ∈ K := by
  classical
  obtain ⟨C, c1, c0, c2, c3⟩ := WhittakerFunctionals.cocompact_A (F := F) (S0 := S0)
  have hM : ∀ {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {C : Set A},
      IsCompact C → IsCompact {b : Sym n A | ∀ i j, b.1 i j ∈ C} := fun c1 =>
    sym_closedEmb.isCompact_preimage (isCompact_pi_infinite
      (s := fun _ : Fin n => {r : Fin n → _ | ∀ b, r b ∈ _}) fun _ => isCompact_pi_infinite fun _ => c1)
  have sc : ∀ {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
      (f : A →+* B), Continuous f → Continuous (symMap (n := n) f) := fun f hf =>
    (continuous_subtype_val.matrix_map hf).subtype_mk _
  have Nc : Continuous fun p : Sym n (RR F S0) × Sym n (Af F S0) => nA p.1 p.2 :=
    ((continuous_pi fun w => continuous_siegelUnipotent.comp ((sc _ ((continuous_apply w).comp continuous_fst)).comp
      continuous_fst)).prodMk (continuous_pi fun v => continuous_siegelUnipotent.comp ((sc _ ((continuous_apply v).comp
        continuous_snd)).comp continuous_fst))).prodMk (continuous_siegelUnipotent.comp continuous_snd)
  refine ⟨_, ((hM (c1.image continuous_fst)).prod (hM (c1.image continuous_snd))).image Nc, fun l u hu hl => ?_⟩
  obtain ⟨b, b', rfl⟩ := exists_adelicSiegelUnipotent_eq hu
  have : ∀ x, ∃ q, x + WhittakerFunctionals.toA F S0 q ∈ C ∧ (x = 0 → q = 0) := fun x => by
    by_cases h : x = 0
    · exact ⟨0, by simpa [h] using c0, fun _ => rfl⟩
    · exact (c3 x).imp fun q hq => ⟨hq, fun e => absurd e h⟩
  choose q hq q0 using this
  let β : Sym n F := ⟨fun i j => q (b.1 i j, b'.1 i j), IsSymm.ext fun i j => by
    rw [(show b.1.IsSymm from b.2).apply, (show b'.1.IsSymm from b'.2).apply]⟩
  obtain ⟨h1, h2, h3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hl
  refine ⟨β, nS_mem_unipotentRadicalSp_wl_iff.2 fun i j e => q0 _ (Prod.ext (RR_ext_evR_evS (fun w => ?_) fun w => ?_) (nS_mem_unipotentRadicalSp_wl_iff.1 h3 i j e)),
    (symMap (toSemilocalRing F S0) β + b, symMap (toFiniteAdelesAway F S0) β + b'), ⟨fun i j => ⟨_, hq (b.1 i j, b'.1 i j), add_comm _ _⟩,
      fun i j => ⟨_, hq (b.1 i j, b'.1 i j), add_comm _ _⟩⟩, ?_⟩
  · exact nS_mem_unipotentRadicalSp_wl_iff.1 (h1 w) i j e
  · exact nS_mem_unipotentRadicalSp_wl_iff.1 (h2 w) i j e
  · rw [← adelicSiegelUnipotent_rational]
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_)) (siegelUnipotent_add₂ _ _)
    · exact siegelUnipotent_add₂ (symMap (evR w) (symMap (toSemilocalRing F S0) β)) (symMap (evR w) b)
    · exact siegelUnipotent_add₂ (symMap (evS v) (symMap (toSemilocalRing F S0) β)) (symMap (evS v) b)
def Cut (l : Fin n → ℤ) (c : Fin n) : Prop := (∃ b, c < b) ∧ ∀ x y, x ≤ c → c < y → l y < l x
theorem Cut.le {l : Fin n → ℤ} {c} (h : Cut l c) : adelicUnipotentRadicalGL F S0 (Fin n) (m0 c) ≤ adelicUnipotentRadicalGL F S0 (Fin n) l :=
  adelicRadicalGL_mono fun a b e => by
    unfold m0; split_ifs with h1 h2 <;> try simp
    exact absurd (h.2 a b h1 (not_le.1 h2)) (not_lt.2 e)
theorem R_le (c : Fin n) : adelicUnipotentRadicalGL F S0 (Fin n) (m0 c) ≤ adelicUnipotentRadicalGL F S0 (Fin n) (m1 c) :=
  adelicRadicalGL_mono fun a b h => by simpa [m1] using h
def UnipotentRadicalIntersection (S0 : Finset (Pl F)) (l : Fin n → ℤ) (c : Fin n) : Subgroup (GA F S0 n) :=
  adelicUnipotentRadicalSp S0 (wl l) ⊓ adelicUnipotentRadicalSp S0 (wl (m1 c))
theorem Cut.levi_mem_unipotentRadicalIntersection {l : Fin n → ℤ} {c} (h : Cut l c) {r} (hr : r ∈ adelicUnipotentRadicalGL F S0 (Fin n) (m0 c)) :
    mA r ∈ UnipotentRadicalIntersection S0 l c := ⟨levi_mem_adelicRadical_iff.2 (h.le hr), levi_mem_adelicRadical_iff.2 (R_le c hr)⟩
theorem unipotentRadicalIntersection_cocompact {l : Fin n → ℤ} {c} (h : Cut l c) : ∃ K : Set (GA F S0 n), IsCompact K ∧ ∀ v ∈ UnipotentRadicalIntersection S0 l c,
    ∃ p ∈ GlobalIntertwining.RationalSiegelParabolic n F, ιG S0 p ∈ UnipotentRadicalIntersection S0 l c ∧ ιG S0 p * v ∈ K := by
  obtain ⟨K1, k1, h1⟩ := adelicRadicalGL_cocompact (F := F) (S0 := S0) (m0 c)
  obtain ⟨K2, k2, h2⟩ := U_cocpt (F := F) (S0 := S0) (n := n)
  refine ⟨K2 * mA '' K1, k2.mul (k1.image E4.continuous_adelicSiegelLevi), fun v hv => ?_⟩
  obtain ⟨r, hr, u, hu, rfl⟩ := dec hv.2
  obtain ⟨ρ, p1, p2⟩ := h1 r hr
  have m := h.levi_mem_unipotentRadicalIntersection (mul_mem p1 hr)
  have mu : u ∈ adelicUnipotentRadicalSp S0 (wl l) := (Subgroup.mul_mem_cancel_left _ (h.levi_mem_unipotentRadicalIntersection hr).1).1 hv.1
  obtain ⟨β, q1, q2⟩ := h2 l _ (mA_conj_mem_siegelRadical (rationalToAdelicGL₃ ρ * r) hu) (mul_mem (mul_mem m.1 mu) (inv_mem m.1))
  refine ⟨nS β * mS ρ, mul_mem ⟨1, β, by simp⟩ ⟨ρ, 0, by simp⟩, ?_, _, q2, _, ⟨_, p2, rfl⟩, ?_⟩
  · rw [ιG_mul, ← mA_ratGL_eq_siegelLevi]
    exact mul_mem ⟨rationalEmbedding_mem_adelicUnipotentRadicalSp.2 q1, U_le c (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (mem_siegelRadical_iff.2 ⟨_, rfl⟩))⟩ (h.levi_mem_unipotentRadicalIntersection p1)
  · simp only [ιG_mul, ← mA_ratGL_eq_siegelLevi, adelicSiegelLevi_mul, mul_assoc, inv_mul_cancel, mul_one]
theorem Cut.fil {l : Fin n → ℤ} {c} (h : Cut l c) {p : Sp n F} (hp : p ∈ GlobalIntertwining.RationalSiegelParabolic n F) (hr : p ∈ unipotentRadicalSp (wl l) F) :
    Fil (wl (m1 c)) (wl (m1 c)) p.val := by
  have r := mem_unipotentRadicalSp.1 hr
  have k : ∀ a b, m0 c a < m0 c b → l a < l b := fun a b e => by
    unfold m0 at e; split_ifs at e with h1 h2 h2 <;> try simp at e
    exact h.2 b a h2 (not_le.1 h1)
  rintro (a | a) (b | b) e <;> simp only [wl, m1, Sum.elim_inl, Sum.elim_inr] at e
  · have := k a b (by omega)
    rw [r _ _ (show wl l (.inl a) ≤ wl l (.inl b) from this.le), one_apply_ne]
    rintro ⟨⟩; omega
  · have := m0_bd c a; have := m0_bd c b; omega
  · obtain ⟨a', b', rfl⟩ := hp
    rw [siegelLevi_mul_siegelUnipotent_val]; simp
  · have := k b a (by omega)
    rw [r _ _ (show wl l (.inr a) ≤ wl l (.inr b) from neg_le_neg this.le), one_apply_ne]
    rintro ⟨⟩; omega
theorem exists_isQ_adelicRadicalGL (c : Fin n) : ∃ ν E, IsQ ((ΓL F S0 (Fin n)).subgroupOf (G1 F S0 _))
    ((adelicUnipotentRadicalGL F S0 (Fin n) (m0 c)).subgroupOf (G1 F S0 _)) ν E := by
  obtain ⟨K1, k1, h1⟩ := adelicRadicalGL_cocompact (F := F) (S0 := S0) (m0 c)
  refine WhittakerFunctionals.exists_quotient_measure_of_cocompact ((((isClosed_adelicRadicalGL (m0 c)).preimage continuous_subtype_val).isClosedEmbedding_subtypeVal).isCompact_preimage
    (isClosed_normOneAdelicGL.isClosedEmbedding_subtypeVal.isCompact_preimage k1)) fun u => ?_
  obtain ⟨γ, p1, p2⟩ := h1 u.1.1 u.2
  exact ⟨⟨⟨_, adelicRadicalGL_le_normOne _ p1⟩, p1⟩, mem_ΓL.2 ⟨γ, rfl⟩, p2⟩
end EisensteinContinuation.L
