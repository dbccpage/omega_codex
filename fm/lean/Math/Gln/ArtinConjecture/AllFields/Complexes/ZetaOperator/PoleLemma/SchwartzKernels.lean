import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.HyperplaneLatticeSpace
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.SoftFiltration
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.TrivialLineBundles
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.Pol
open Matrix Ch ArtinAllFields.Cx Lc Topology Filter Function
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K Q R W : Type} [Field K] [NumberField K] [CommGroup Q] [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)}
  {θ : (Af K)ˣ →* Q} {κ κ' : space p n S θ → R} {a b u : GA K (n + 1)} {y M : Mat K (n + 1) (n + 1)}

theorem tri_of_mem_bor (tri : b ∈ BorelIwasawa.borel₂ (n + 1) K) : Tri S b.val := Matrix.ext fun i j => by
  simp only [eL, eH, mul_diagonal, diagonal_mul]
  split_ifs with x y <;> simp
  rw [x, show b.val (.last n) j = 0 from tri (Fin.lt_last_iff_ne_last.2 y)]; simp

def ex (κ : space p n S θ → R) (a : GA K (n + 1)) (y : Mat K (n + 1) (n + 1)) : R := extend Subtype.val κ 0 ((a : GA K (n + 1) ⧸ hyperplaneStabiliser p n S θ), y)

theorem ex_val (z : space p n S θ) (e : a = z.1.1) : ex κ a z.1.2 = κ z := by rw [ex, e]; exact Subtype.val_injective.extend_apply _ _ z
theorem ex_eq (h : SameFirstColumns S (y * a.val) b) : ex κ a y = κ ⟨(a, y), a, b, rfl, h⟩ := ex_val ⟨(a, y), _⟩ rfl
theorem ex_off (h : ¬ ∃ b, SameFirstColumns S (y * a.val) b) : ex κ a y = 0 := extend_apply' _ _ _ fun ⟨z, e⟩ => h ((mem_space (z := ((a : GA K (n + 1) ⧸ hyperplaneStabiliser p n S θ), y)) rfl).1 (e ▸ z.2))
theorem ex_ext (h : ∀ a y, ex κ a y = ex κ' a y) : κ = κ' := funext fun z => by rw [← ex_val (κ := κ) z z.1.1.out_eq, h, ex_val z z.1.1.out_eq]
theorem ex_mul_of_mem_stb (m : u ∈ hyperplaneStabiliser p n S θ) : ex κ (a * u) y = ex κ a y := by rw [ex, QuotientGroup.mk_mul_of_mem _ m, ex]
theorem ex_add : ex (κ + κ') a y = ex κ a y + ex κ' a y := by unfold ex extend; split_ifs <;> simp
theorem ex_smul (r : R) : ex (r • κ) a y = r * ex κ a y := by unfold ex extend; split_ifs <;> simp

theorem ex_out (F : GA K (n + 1) → Mat K (n + 1) (n + 1) → R) (inv : ∀ u ∈ hyperplaneStabiliser p n S θ, F (a * u) y = F a y) (su : (¬ ∃ b, SameFirstColumns S (y * a.val) b) → F a y = 0) :
    ex (fun z : space p n S θ => F z.1.1.out z.1.2) a y = F a y := by
  obtain ⟨b, h⟩ | h := em (∃ b, SameFirstColumns S (y * a.val) b)
  · obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (hyperplaneStabiliser p n S θ) a
    rw [ex_eq h, ← inv u u.2, ← e]
  · rw [ex_off h, su h]

theorem ex_rep (g : GA K (n + 1) × GA K (n + 1)) : ex (rep R _ _ R g κ) a y = ex κ (g.1⁻¹ * a) (g.2⁻¹.val * y * g.1.val) := by
  obtain ⟨b, h⟩ | h := em (∃ b, SameFirstColumns S (y * a.val) b)
  · rw [ex_eq h, rep_apply]; exact (ex_val (a := g.1⁻¹ * a) (g⁻¹ • (⟨(a, y), a, b, rfl, h⟩ : space p n S θ)) rfl).symm
  · rw [ex_off h, ex_off fun ⟨b, k⟩ => h ⟨g.2 * b, by simpa [mul_assoc] using k.left g.2⟩]

section
variable (hθ : IsTheta S θ)
include hθ

theorem ex_smooth (h : κ ∈ schwartzFunctions₂ R _) : IsLocallyConstant fun z : Pt (n + 1) (n + 1) K => ex κ z.1 z.2 := by
  obtain ⟨s, c, e⟩ := hθ.exists_sec p n
  have := T2Space.of_injective_continuous (LeftInverse.injective e) c
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).2 ((h.2.continuous_extend_zero hθ.isOpen h.1.continuous).comp (QuotientGroup.continuous_mk.prodMap continuous_id))

theorem ex_compact (h : κ ∈ schwartzFunctions₂ R _) : ∃ C C', IsCompact C ∧ IsCompact C' ∧ ∀ a y, ex κ a y ≠ 0 → y ∈ C' ∧ ∃ u ∈ hyperplaneStabiliser p n S θ, a * u ∈ C := by
  obtain ⟨s, c, e⟩ := hθ.exists_sec p n
  refine ⟨_, _, IsCompact.image h.2 (c.comp continuous_subtype_val.fst), IsCompact.image h.2 continuous_subtype_val.snd, fun a y ne => ?_⟩
  obtain ⟨b, k⟩ := not_not.1 (mt ex_off ne)
  rw [ex_eq k] at ne
  exact ⟨⟨_, subset_tsupport _ ne, rfl⟩, _, QuotientGroup.eq.1 (e a).symm, _, subset_tsupport _ ne, by simp⟩

variable [Finite Q]

theorem mem_schwartzFunctions_of_compact_support (lc : IsLocallyConstant fun z : Pt (n + 1) (n + 1) K => ex κ z.1 z.2) {C C'} (c : IsCompact C) (c' : IsCompact C')
    (su : ∀ a y, ex κ a y ≠ 0 → y ∈ C' ∧ ∃ u ∈ lat p (n + 1) S, a * u ∈ C) : κ ∈ schwartzFunctions₂ R _ := by
  obtain ⟨s, sc, e⟩ := hθ.exists_sec p n
  have := T2Space.of_injective_continuous (LeftInverse.injective e) sc
  choose l _ hl using hθ.surj
  have cp := (((((isCompact_cong (p := 1)).prod c).image (continuous_mix S)).mul (Set.finite_range fun g => dU n S (l g)).isCompact).prod c').inter_right
    (lc.isOpen_fiber 0).isClosed_compl |>.image ((QuotientGroup.continuous_mk (N := hyperplaneStabiliser p n S θ)).prodMap continuous_id)
  refine ⟨?_, .of_support_subset_isCompact (IsInducing.subtypeVal.isCompact_preimage' cp ?_) fun z ne => ?_, Set.subset_univ _⟩
  · convert lc.comp_continuous ((sc.prodMap continuous_id).comp (continuous_subtype_val (p := (· ∈ space p n S θ)))) using 1
    exact funext fun z => (ex_val z (e _)).symm
  · rintro _ ⟨z, ⟨-, ne⟩, rfl⟩
    exact ⟨⟨((z.1 : GA K (n + 1) ⧸ hyperplaneStabiliser p n S θ), z.2), (mem_space rfl).2 (not_not.1 (mt ex_off ne))⟩, rfl⟩
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective z.1.1
  rw [mem_support, ← ex_val (κ := κ) z ha] at ne
  obtain ⟨my, u, mu, ma⟩ := su _ _ ne
  obtain ⟨b, tri, k⟩ := BorelIwasawa.iwasawa a
  have tri : Tri S b.val := tri_of_mem_bor tri
  obtain ⟨h, row⟩ := (tri.rel (g := mix S (b, u)) (part_eq_iff.1 Tr.part_mix.symm)).corner hθ.fin
  have st : mix S (b, u) * dU n S (l (θ h)⁻¹) ∈ hyperplaneStabiliser p n S θ :=
    ⟨mul_mem (by rwa [Lat.mem, Tr.part_mix']) (dU_mem_lat _), h * l (θ h)⁻¹, by simp [hl, ← mul_assoc, row, smul_smul]⟩
  refine ⟨(a * (mix S (b, u) * dU n S (l (θ h)⁻¹)), z.1.2), ⟨⟨⟨_, ⟨(a, a) * (b, u), ⟨k, ma⟩, rfl⟩, _, ⟨(θ h)⁻¹, rfl⟩, ?_⟩, my⟩, (ex_mul_of_mem_stb st).trans_ne ne⟩,
    Prod.ext ((QuotientGroup.mk_mul_of_mem _ st).trans ha) rfl⟩
  rw [map_mul, mix_eq S a, part_mul_compl]; exact mul_assoc ..

variable (p n R) in
theorem exists_deck : ∃ σ : Representation R Q (space p n S θ → R), (∀ h κ a y, ex (σ (θ h)⁻¹ κ) a y = ex κ (a * dU n S h) y) ∧ ∀ g, ∀ κ ∈ schwartzFunctions₂ R _, σ g κ ∈ schwartzFunctions₂ R _ := by
  have su (g) : ∃ h, (θ h)⁻¹ = g := (hθ.surj g⁻¹).imp (by simp +contextual)
  obtain ⟨σ, e⟩ : ∃ σ : Q → (space p n S θ → R) → space p n S θ → R, ∀ h κ a y, ex (σ (θ h)⁻¹ κ) a y = ex κ (a * dU n S h) y := by
    choose l hl using su
    refine ⟨fun g κ z => ex κ (z.1.1.out * dU n S (l g)) z.1.2, fun h κ a y => ?_⟩
    have key (u) (m : u ∈ hyperplaneStabiliser p n S θ) : ex κ (a * u * dU n S (l (θ h)⁻¹)) y = ex κ (a * dU n S h) y := by
      obtain ⟨m, c, t, row⟩ := m
      rw [← ex_mul_of_mem_stb (a := a * dU n S h) (u := dU n S h⁻¹ * u * dU n S (l (θ h)⁻¹)) ⟨mul_mem (mul_mem (dU_mem_lat _) m) (dU_mem_lat _), h⁻¹ * c * l (θ h)⁻¹,
        by simp [t, inv_inj.1 (hl _)], by simp [← mul_assoc, row, smul_smul, -map_inv]⟩]
      simp [mul_assoc]
    have one := key 1 (one_mem _)
    rw [mul_one] at one
    exact (ex_out (fun a => ex κ (a * dU n S _)) (fun u m => (key u m).trans one.symm) fun no => one.trans
      (ex_off fun ⟨b, k⟩ => no ⟨b, .trans (by simp [mul_assoc]) k⟩)).trans one
  have lin (g) : IsLinearMap R (σ g) := by
    obtain ⟨h, rfl⟩ := su g
    exact ⟨fun _ _ => ex_ext (by simp only [e, ex_add, implies_true]), fun _ _ => ex_ext (by simp only [e, ex_smul, implies_true])⟩
  have one (κ) : σ 1 κ = κ := ex_ext (by simpa only [map_one, inv_one, mul_one] using e 1 κ)
  have mul (g g' κ) : σ (g * g') κ = σ g (σ g' κ) := by
    obtain ⟨h, rfl⟩ := su g
    obtain ⟨h', rfl⟩ := su g'
    exact ex_ext fun a y => by rw [← mul_inv, ← θ.map_mul, e, e, e, map_mul, mul_assoc]
  suffices ∀ g, ∀ κ ∈ schwartzFunctions₂ R _, σ g κ ∈ schwartzFunctions₂ R _ from ⟨⟨⟨fun g => (lin g).mk', LinearMap.ext one⟩, fun g g' => LinearMap.ext (mul g g')⟩, e, this⟩
  intro g κ m
  obtain ⟨h, rfl⟩ := su g
  obtain ⟨C, C', c, c', s⟩ := ex_compact hθ m
  refine mem_schwartzFunctions_of_compact_support hθ (κ := σ _ κ) ?_ c c' fun a y ne => (s _ _ (e .. ▸ ne)).imp_right fun ⟨u, m, k⟩ => ⟨_, mul_mem (dU_mem_lat h) m.1, by rwa [← mul_assoc]⟩
  simp only [e]
  exact (ex_smooth hθ m).comp_continuous ((continuous_mul_const (dU n S h)).prodMap continuous_id)
end

variable {m : GA K (n + 1) ⧸ lat p (n + 1) S} {f : GA K (n + 1) → W}

def ft (m : GA K (n + 1) ⧸ lat p (n + 1) S) (f : GA K (n + 1) → W) (M : Mat K (n + 1) (n + 1)) : W := if h : ∃ b : GA K (n + 1), b = m ∧ SameFirstColumns S M b then f h.choose else 0

variable (p S) in
def Flat (f : GA K (n + 1) → W) : Prop := ∀ a, ∀ u ∈ lat p (n + 1) S, u.val * eH n S = eH n S → f (a * u) = f a

theorem Flat.ft_eq_of_sameFirstColumns (h : Flat p S f) (e : b = m) (k : SameFirstColumns S M b) : ft m f M = f b := by
  have x : ∃ b : GA K (n + 1), b = m ∧ SameFirstColumns S M b := ⟨b, e, k⟩
  rw [ft, dif_pos x, ← h _ _ (QuotientGroup.eq.1 (x.choose_spec.1.trans e.symm)) (SameFirstColumns.eq (k.symm.trans x.choose_spec.2)), mul_inv_cancel_left]

theorem mk_mix (a b : GA K (n + 1)) : ((mix S (a, b) : GA K (n + 1)) : GA K (n + 1) ⧸ lat p (n + 1) S) = b := QuotientGroup.eq.2 (by simp [Lat.mem, Tr.part_mix'])

variable (m M) in
theorem exists_sameFirstColumns_or_not : (∃ b : GA K (n + 1), b = m ∧ SameFirstColumns S M b) ∨ ¬ ∃ b, SameFirstColumns S M b :=
  (em _).imp_left fun ⟨b, h⟩ => ⟨mix S (b, m.out), (mk_mix _ _).trans m.out_eq, Eq.trans h (mul_eH_eq_of_rel (part_eq_iff.1 Tr.part_mix.symm))⟩

variable (m) in
theorem uniform (hθ : IsTheta S θ) (h : κ ∈ schwartzFunctions₂ R _) (fl : Flat p S f) (sm : ∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a) (y) :
    ∀ᶠ z : Pt (n + 1) (n + 1) K in 𝓝 (1, y), ∀ a, ex κ (z.1 * a) z.2 • ft m f (z.2 * (z.1 * a).val) = ex κ a y • ft m f (y * a.val) := by
  obtain ⟨C, _, c, -, su⟩ := ex_compact hθ h
  have := ((isCompact_cong (p := 1)).mul c).eventually_forall_of_forall_eventually (x₀ := ((1, y) : Pt (n + 1) (n + 1) K))
    (P := fun z a => ∀ u ∈ hyperplaneStabiliser p n S θ, ex κ (z.1 * a * u) z.2 • ft m f (z.2 * (z.1 * a).val * u.val) = ex κ (a * u) y • ft m f (y * a.val * u.val)) fun a _ => by
      have e := ((ex_smooth hθ h).comp_continuous (f := fun w : Pt (n + 1) (n + 1) K × GA K (n + 1) => (w.1.1 * w.2, w.1.2)) (by apply Continuous.prodMk; cts [])).eventually_eq ((1, y), a)
      have e' := ((ex_smooth hθ h).comp_continuous (f := fun w : Pt (n + 1) (n + 1) K × GA K (n + 1) => (w.2, y)) (by apply Continuous.prodMk; cts [])).eventually_eq ((1, y), a)
      simp only [Function.comp_apply, one_mul] at e e'
      obtain ⟨b, rfl, k⟩ | no := exists_sameFirstColumns_or_not (y * a.val) m; swap
      · filter_upwards [e, e'] with w e e' u m
        simp [ex_mul_of_mem_stb m, e, e', ex_off no]
      have : ∀ᶠ M in 𝓝 (y * a.val), ∀ u ∈ hyperplaneStabiliser p n S θ, ft (b : GA K (n + 1) ⧸ lat p (n + 1) S) f (M * u.val) = f (b * u) := (k.near hθ.fin sm).mono fun M ⟨k, s, e, h⟩ u m => by
        rw [fl.ft_eq_of_sameFirstColumns _ (h.right (tri_of_mem_stb m)), mul_assoc, s]
        rw [QuotientGroup.mk_mul_of_mem _ m.1, QuotientGroup.eq, ← e]; simp [Lat.mem, part_part]
      filter_upwards [e, e', (Continuous.tendsto' (f := fun w : Pt (n + 1) (n + 1) K × GA K (n + 1) => w.1.2 * (w.1.1 * w.2).val) (by cts []) _ _ (by simp)).eventually this,
        (Continuous.tendsto (f := fun w : Pt (n + 1) (n + 1) K × GA K (n + 1) => y * w.2.val) (by cts []) ((1, y), a)).eventually this] with w e e' x x' u m
      rw [ex_mul_of_mem_stb m, ex_mul_of_mem_stb m, e, e', x u m, x' u m]
  filter_upwards [this, continuousAt_fst.eventually (isOpen_cong.eventually_mem (cong 1 K (n + 1)).one_mem)] with z h k a
  obtain ⟨u, m, c⟩ | no := em (∃ u ∈ hyperplaneStabiliser p n S θ, a * u ∈ (cong 1 K (n + 1) : Set _) * C)
  · simpa [mul_assoc] using h _ c _ (inv_mem m)
  rw [show ex κ a y = 0 from by_contra fun ne => no ((su _ _ ne).2.imp fun u h => ⟨h.1, 1, one_mem _, _, h.2, one_mul _⟩),
    show ex κ (z.1 * a) z.2 = 0 from by_contra fun ne => no ((su _ _ ne).2.imp fun u h => ⟨h.1, z.1⁻¹, Subgroup.inv_mem _ k, _, h.2, by simp [mul_assoc]⟩), zero_smul, zero_smul]

open EndAndLeviPositions in
theorem SameFirstColumns.alive {X : Side p K} {𝓘} (lev : IsLev p S) (pr : IsProper n 𝓘) (pos : n ≠ 0) (h : SameFirstColumns S (y * a.val) b) {r : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K (n + 1))}
    (al : a ∈ X.alive (X.allow S (step n 𝓘 ∅)) (r.map forget)) (st : ∀ F, Shares (r.map pairUp) F → X.Stable .univ F y) :
    ¬ (fib K (n + 1) (n + 1)).bd (r.map Prod.fst) ∧ ((fib K (n + 1) (n + 1)).ok (r.map Prod.fst) → b ∈ X.alive (X.allow S (step n 𝓘 .univ)) (r.map Prod.snd)) := by
  have c : Carries S n y a b := fun v m i j lt => by
    have ne : j ≠ .last n := Fin.ne_of_lt lt
    by_cases e : i = j <;> simpa [eH, ev_idem, m, ne, e, Fin.val_inj, ← mul_assoc] using congrArg (ev v) (congrFun₂ h.eq i j)
  have key {F} (G : CoordSubspace K (n + 1)) (sh : Shares (r.map Prod.fst) (F, Module.finrank K G)) (sh' : G = ⊥ ∨ G = ⊤ ∨ Shares (r.map Prod.snd) G) :
      X.Allows (X.allow S (step n 𝓘 ∅)) F a ∧ X.Stable S (F, G) y :=
    ⟨al F (List.forall_mem_map.2 fun v m => ⟨_, sh _ (List.mem_map_of_mem m), rfl⟩), fun v _ => st (F, G)
      (List.forall_mem_map.2 fun v m => ⟨sh _ (List.mem_map_of_mem m), sh'.imp_right (.imp_right (· _ (List.mem_map_of_mem m)))⟩) v trivial⟩
  refine ⟨fun ⟨F, bd⟩ => ?_, fun ok G sh => ?_⟩; swap
  · by_cases b : G = ⊥; exact .inl b
    by_cases t : G = ⊤; exact .inr (.inl t)
    obtain ⟨F, s⟩ := ok (Module.finrank K G) (Nat.pos_of_ne_zero (by simpa)) (by simpa using Submodule.finrank_lt t)
    obtain ⟨al, st⟩ := key G s (.inr (.inr sh))
    exact X.allows_bar c st lev pr al
  suffices ∀ G : CoordSubspace K (n + 1), G = ⊥ ∨ G = ⊤ → Shares (r.map Prod.fst) (F, Module.finrank K G) → Module.finrank K F = Module.finrank K G by
    obtain ⟨ne, s⟩ | ⟨ne, s⟩ := bd
    · simpa [s, ne] using this ⊥
    · exact ne (Submodule.eq_top_of_finrank_eq (by simpa [s] using this ⊤))
  intro G e sh
  obtain ⟨al, st⟩ := key G sh (e.imp_right .inl)
  obtain ⟨T, t, al⟩ := (allows_iff lev).1 al
  obtain ⟨T', t', eq, std⟩ := (dom_of_jump n.le_succ n.le_succ (X.jump_of_carries c st)).type lev le_rfl le_rfl t
  have e : Module.finrank K G = 0 ∨ Module.finrank K G = n + 1 := by obtain rfl | rfl := e <;> simp
  have un {T : Finset ℕ} (h : T ⊆ .range (n + 1) ∧ T.card = Module.finrank K G) : T = .range (Module.finrank K G) := by
    obtain e | e := e <;> rw [e] at h ⊢
    exacts [Finset.card_eq_zero.1 h.2, Finset.eq_of_subset_of_card_le h.1 (by simp [h.2])]
  obtain rfl := un (type_subset lev t')
  rw [← (type_subset lev t).2]
  obtain rfl | rfl | ⟨-, s⟩ := al
  · obtain e | e := e <;> rw [e] at eq ⊢ <;> simp [pos] at eq ⊢
  · obtain e | e := e <;> rw [e, eq_comm] at eq ⊢ <;> simp [pos] at eq ⊢
  · have := s (std fun v _ => un ⟨pos_subset .., EndAndLeviPositions.card_pos ..⟩)
    obtain e | e := e <;> simp [step, ← eq, e, pr.1, pr.2] at this

end ArtinAllFields.Zeta.Pol
