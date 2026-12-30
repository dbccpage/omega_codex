import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.ClosedSupportChains
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Filter Topology
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Ch ArtinAllFields.Cx Lc
open Kron (IsTest IsDist kuhn map_kuhn)
open Bd.Loc (SchwartzSubmodule)
open ArtinSoluble.Z.K (prism map_prism map_cob cob_mem prism_mem cob_map cob_congr)
attribute [-simp] Subgroup.coe_subtype
variable {R G V X ι : Type} [CommRing R] [Group G] [MulAction G V] [MulAction G X] [TopologicalSpace X] [T2Space X] [ContinuousConstSMul G X]
  {m p : ℕ} [hp : Fact p.Prime]

theorem prism_nat {V V' M : Type} [AddCommGroup M] {f : V → V} {f' : V' → V'} {g : V → V'} (h : ∀ v, f' (g v) = g (f v)) (c : List V' → M) (s : List V) :
    prism id f' c (s.map g) = prism id f (fun t => c (t.map g)) s := by
  induction s generalizing c <;> simp [prism, Function.comp_def, *]

theorem exists_floor (nil : IsNilpotent (p : R)) : ∃ F : ℚ_[p] → R, IsLocallyConstant F ∧ ∀ x, F (x + 1) = F x + 1 := by
  obtain ⟨e, nil⟩ := nil
  have g : ℤ_[p] →+* R := (ZMod.castHom (ringChar.dvd (x := p ^ e) (by simpa)) R).comp (PadicInt.toZModPow e)
  let L := (PadicInt.subring p).toAddSubgroup
  let fl (x : ℚ_[p]) : ℤ_[p] := ⟨-(x : ℚ_[p] ⧸ L).out + x, (QuotientAddGroup.eq (s := L)).1 (Quotient.out_eq _)⟩
  have k (x) (a : ℤ_[p]) : fl (x + a) = fl x + a := Subtype.ext (by
    change _ + _ = _ + _ + _
    rw [QuotientAddGroup.mk_add_of_mem (s := L) x a.2, add_assoc])
  have ne : (p : ℚ_[p]) ^ e ≠ 0 := pow_ne_zero _ (mod_cast hp.1.ne_zero)
  refine ⟨fun x => g (fl x), (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, fun x => by simpa using congrArg g (k x 1)⟩
  filter_upwards [Metric.closedBall_mem_nhds x (norm_pos_iff.2 ne)] with y h
  obtain ⟨a, ha⟩ : ∃ a : ℤ_[p], (a : ℚ_[p]) = (y - x) / p ^ e :=
    ⟨⟨_, by rwa [norm_div, div_le_one (norm_pos_iff.2 ne), ← dist_eq_norm]⟩, rfl⟩
  simpa [ha, mul_div_cancel₀ _ ne, nil] using congrArg g (k x (p ^ e * a))

namespace Supp.Series
variable {Z : Supp G V X} {S T : List G} {σ τ : G} (h : Z.Series p S)
include h

theorem coord' (s : τ :: T <:+ S) : ∃ ψ : X → ℚ_[p], Continuous ψ ∧ (∀ t ∈ gp T, ∀ y, ψ (t • y) = ψ y) ∧ ∀ (n : ℕ) y, ψ (τ ^ n • y) = ψ y + n := by
  obtain ⟨ψ, c, a, b⟩ := h.coord s
  refine ⟨ψ, c, fun t m => ?_, fun n y => by induction n <;> simp [pow_succ', mul_smul, add_assoc, *]⟩
  induction m using Subgroup.closure_induction with
  | mem t m => exact a t m
  | one => simp
  | mul _ _ _ _ a b => simp [mul_smul, a, b]
  | inv t _ a => exact fun y => by rw [← a, smul_inv_smul]

theorem periodic (m : σ ∈ S) (f : SchwartzSubmodule R X) : ∀ᶠ n in atTop, rep R X (σ ^ (Nat.factorial n)) f = f := by
  refine (mem_event.1 (mem_of_levels (f := f) (Q := event atTop (fun n => rep R X (σ ^ (Nat.factorial n)) - 1) ⊥) fun r _ u => ?_)).mono fun _ => sub_eq_zero.1
  refine (h.smooth σ m _ u).mono fun n k => sub_eq_zero.2 (Subtype.ext (funext fun y => ?_))
  simp only [rep_apply, Module.End.one_apply, one_val u, ← k (_⁻¹ • y), smul_inv_smul]

theorem inj (s : τ :: T <:+ S) (x) (k : Z.ρ R τ x - x ∈ aug (Z.ρ R) T) : x ∈ aug (Z.ρ R) T := by
  obtain _ | ⟨⟨y⟩⟩ := isEmpty_or_nonempty X
  · rw [show x = 0 from Z.ext .id 0 (fun _ _ => Z.gen_null isEmptyElim) x]; exact zero_mem _
  obtain ⟨ψ, -, a, b⟩ := h.coord' s
  obtain ⟨l, hl⟩ := Z.exists_finset x
  have pw (n : ℕ) : Z.ρ R (τ ^ n) x - x ∈ aug (Z.ρ R) T := by
    induction n with
    | zero => simp
    | succ n ih => simpa [pow_succ'] using add_mem (h.central.act (tail s) (head s) ih) k
  have (s u : List V) : ∀ᶠ n : ℕ in cofinite, ∀ δ ∈ gp T, s.map ((δ * τ ^ n) • ·) = u → s = [] := by
    refine eventually_cofinite.2 (Set.Subsingleton.finite fun n x n' x' => ?_)
    push Not at x x'
    obtain ⟨δ, m, rfl, ne⟩ := x
    obtain ⟨δ', m', e, -⟩ := x'
    simpa [mul_smul, a _ m, a _ m', b] using congrArg (fun γ : G => ψ (γ • y)) ((Z.valid R).list_free ne e.symm)
  obtain ⟨n, hn⟩ := (l.eventually_all.2 fun s _ => l.eventually_all.2 fun u _ => this s.1 u.1).exists
  obtain ⟨Q, hQ⟩ : ∃ Q : List V → Prop, ∀ {s}, Q s ↔ ∃ u ∈ l, ∃ δ ∈ gp T, s.map (δ • ·) = u.1 := ⟨_, Iff.rfl⟩
  have e1 : Z.cut R Q x = x := hl _ 1 fun s f m => Z.cut_gen.trans (if_pos (hQ.2 ⟨_, m, 1, one_mem _, by simp⟩))
  have e2 : Z.cut R Q (Z.ρ R (τ ^ n) x) = 0 := hl (Z.cut R Q * Z.ρ R _) 0 fun s f m => by
    rw [Module.End.mul_apply, ρ_gen, cut_gen, LinearMap.zero_apply, ite_eq_right_iff, hQ]
    rintro ⟨u, k, δ, d, e⟩
    obtain rfl : s = [] := hn _ m u k δ d (by simp [← e, mul_smul])
    simp
  have := aug_comm (Z.cut R Q) (fun t m => Z.ρ_cut fun s => by
    simp only [hQ]
    exact exists_congr fun u => and_congr_right' ((Equiv.mulRight t).exists_congr fun δ => by
      simp [mul_mem_cancel_right (mem_generatedSubgroup_of_mem m), mul_smul, Function.comp_def])) (pw n)
  rwa [map_sub, e1, e2, zero_sub, neg_mem_iff] at this

variable (nil : IsNilpotent (p : R))
include nil

theorem rises (s : τ :: T <:+ S) (n) : ∃ φ, Rises (rep R X) T (τ ^ (Nat.factorial n)) (mul φ) ∧ Rises (Z.ρ R) T (τ ^ (Nat.factorial n)) (Z.μ φ) := by
  obtain ⟨ψ, c, a, b⟩ := h.coord' s
  obtain ⟨F, lc, e⟩ := exists_floor nil
  obtain ⟨φ, r⟩ : ∃ φ, Rises (rep R X) T (τ ^ (Nat.factorial n)) (mul φ) := by
    refine ⟨⟨fun y => -F (ψ y / (Nat.factorial n)), (lc.comp_continuous (c.div_const _)).neg⟩, fun t m f => ?_, fun f => ?_⟩ <;> ext y
    · simp [a _ (inv_mem (mem_generatedSubgroup_of_mem m))]
    obtain ⟨y, rfl⟩ := MulAction.surjective (τ ^ (Nat.factorial n)) y
    simp [-map_pow, b, add_div, Nat.factorial_ne_zero, e]; ring
  exact ⟨φ, r, fun t m => Z.ext (Z.ρ R t * Z.μ φ) (Z.μ φ * Z.ρ R t) fun _ _ => by simp [r.comm t m],
    Z.ext (Z.ρ R _ * Z.μ φ) (Z.μ φ * Z.ρ R _ + Z.ρ R _) fun _ _ => by simp [-map_pow, r.rise]⟩

theorem reg : Reg (Z.ρ R) (Z.D R) S := by
  refine ⟨Z.D_D, Z.D_ρ, h.central, fun _ _ => h.inj, fun _ _ s n => (h.rises nil s n).elim fun φ k => ⟨_, k.2, Z.D_μ φ⟩, fun σ m x dx => ?_⟩
  obtain ⟨l, hl⟩ := Z.exists_finset x
  obtain ⟨n, k⟩ := (l.eventually_all.2 fun a _ => h.periodic m a.2).exists
  obtain ⟨F, -, e⟩ := (h.fix _ (pow_mem (mem_generatedSubgroup_of_mem m) n.factorial)).exists_prism_homotopy R
  refine ⟨n, F x, ?_⟩
  rw [hl (Z.ρ R _) _ fun s f m => .trans (by rw [ρ_gen, k _ m]) (e s f).symm]; simp [dx]

variable [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem low (sp : ∀ i < m, ∀ y, Spans (y ∈ Z.Z ·) i ∅) {n : ℤ} (lt : n < m + S.length) {x} (dx : Z.D R x ∈ aug (Z.ρ R) S) :
    Z.P R n x ∈ boundariesSupAugmentation (Z.ρ R) (Z.D R) S := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + S.length := ⟨_, (sub_add_cancel _ _).symm⟩
  simpa using (h.reg nil).spans (M := Unit) (fun k => Z.P R (i + k)) (fun k => by simpa [add_assoc] using Z.D_P (R := R) (i + k)) (fun _ => Z.ρ_P _) 1 ⊤ 0
    (by simp) (by simp) (by simp) (by simp) (fun _ _ _ _ => ⟨0, ⟨by simp, by simp⟩, by simp⟩) (fun x dx => ⟨0, trivial, by
      rw [map_zero, sub_zero]
      obtain i | i := i
      · exact (Submodule.Quotient.mk_eq_zero _).1 (Z.of_points (Z.D R).range.mkQ (by simp) (fun y => ⟨_, sp i (by simpa using lt) y, by simp⟩) dx)
      · rw [Z.ext (Z.P R _) 0 fun s f => Z.cut_gen.trans (by obtain _ | ⟨v, s⟩ := s; simp; exact if_neg (by rw [List.length_cons]; omega))]; simp⟩) List.suffix_rfl dx

theorem top {z : ι → Finset (Fin m) → V} {W} (cu : Z.Cubes S z W) {N : Submodule R (Z.ClosedSupportChains R)} (le : boundariesSupAugmentation (Z.ρ R) (Z.D R) S ≤ N)
    (tor : ∀ i U, IsTest (W i) U → (∀ t ∈ S, ∀ y, t • y ∈ U ↔ y ∈ U) → torus (z i) S (Z.gen · (one R U)) ∈ N) {x} (dx : Z.D R x ∈ aug (Z.ρ R) S) :
    Z.P R (m + S.length) x ∈ N := by
  obtain ⟨j, hj⟩ : ∃ j : List G → (ι →₀ SchwartzSubmodule R X) →ₗ[R] Z.ClosedSupportChains R, ∀ T i f, j T (.single i f) = torus (z i) T (Z.gen · f) :=
    ⟨fun T => Finsupp.lsum R fun i => torus (z i) T Z.gen, fun T i f => by rw [Finsupp.lsum_single]; exact map_torus (LinearMap.applyₗ (R := R) f) _ _ _⟩
  obtain ⟨π, hπ⟩ : ∃ π : Representation R G (ι →₀ SchwartzSubmodule R X), ∀ γ, π γ = Finsupp.mapRange.linearMap (rep R X γ) :=
    ⟨⟨⟨fun γ => Finsupp.mapRange.linearMap (rep R X γ), by ext : 2; simp⟩, fun _ _ => by ext : 2; simp⟩, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Submodule R (ι →₀ SchwartzSubmodule R X), ∀ {f}, f ∈ Q ↔ ∀ i, ∀ y ∉ W i, (f i).1 y = 0 :=
    ⟨⨅ i, (vanish R R (W i)ᶜ).comap ((SchwartzSubmodule R X).subtype ∘ₗ Finsupp.lapply i), by simp⟩
  have bd ⦃τ T⦄ (s : τ :: T <:+ S) (f) (c : Z.D R (j T (π τ f)) ∈ aug (Z.ρ R) T) :
      Z.D R (j (τ :: T) (π τ f)) - (Z.ρ R τ (j T f) - j T (π τ f)) ∈ aug (Z.ρ R) T := by
    obtain ⟨F, a, b⟩ := (h.fix τ (mem_generatedSubgroup_of_mem (head s))).exists_prism_homotopy R
    have e1 : j (τ :: T) = F ∘ₗ j T := Finsupp.lhom_ext fun i f => by simp [hj, map_torus, a, torus]
    have e2 : Z.ρ R τ ∘ₗ j T = (1 + Z.D R * F + F * Z.D R) ∘ₗ j T ∘ₗ π τ := Finsupp.lhom_ext fun i f => by
      generalize 1 + Z.D R * F + F * Z.D R = F' at b
      simp [hj, map_torus, hπ, b]
    convert neg_mem (aug_comm F (fun t m => Z.ext (Z.ρ R t * F) (F * Z.ρ R t) fun r f => ?_) c) using 1
    · rw [← LinearMap.comp_apply (Z.ρ R τ), e2, e1]; simp; abel
    simp only [Module.End.mul_apply, a, ρ_gen, map_prism]
    rw [prism_nat (f := (τ • ·)) fun v => by simp only [smul_smul, cu.comm τ (head s) t ((tail s).subset m)]]
  have cyc {T} (s : T <:+ S) {f} (q : f ∈ Q) (fix : ∀ t ∈ T, π t f = f) : Z.D R (j T f) ∈ aug (Z.ρ R) T := by
    induction T with
    | nil =>
      rw [← f.sum_single]; simp only [map_finsuppSum, hj, torus, map_kuhn, D_gen]
      exact sum_mem fun i _ => cu.cycle i _ _ fun s d => Z.gen_null fun y m => hQ.1 q i y (Set.disjoint_right.1 d m)
    | cons τ T ih =>
      rw [List.forall_mem_cons] at fix
      have := bd s f
      rw [fix.1] at this
      exact mem_aug.2 ⟨_, this (ih (tail s) fix.2)⟩
  have act (σ) (m : σ ∈ S) (f) (q : f ∈ Q) : π σ f ∈ Q := hQ.2 fun i y n => by
    rw [hπ]; exact hQ.1 q i _ fun k => n (by simpa using cu.act σ m i _ k)
  have comm (σ) (m : σ ∈ S) (τ) (k : τ ∈ S) (f) : π σ (π τ f) = π τ (π σ f) := by simpa using congrArg (π · f) (cu.comm σ m τ k)
  refine ((h.reg nil).spans (fun k => Z.P R (m + k)) (fun k => by simpa [add_assoc] using Z.D_P (R := R) (m + k)) (fun _ => Z.ρ_P _) π Q j act comm
    (fun σ m f => ?_) (fun τ T s f q fix => bd s f (cyc (tail s) (act τ (head s) f q) fun t m => by rw [comm t ((tail s).subset m) τ (head s), fix t m]))
    (fun τ T s n => ?_) (fun x dx => ?_) List.suffix_rfl dx).elim fun f ⟨q, fix, b⟩ => (N.sub_mem_iff_left ?_).1 (le b)
  · exact (f.finite_range.eventually_all.2 fun a _ => h.periodic m a).exists.imp fun n k => by rw [hπ]; exact Finsupp.ext fun i => k _ ⟨i, rfl⟩
  · obtain ⟨φ, a, b⟩ := h.rises nil s n
    refine ⟨Finsupp.mapRange.linearMap (mul φ), ⟨fun t m f => ?_, fun f => ?_⟩, fun f q => ⟨hQ.2 fun i y n => by simp [hQ.1 q i y n], fun k => ?_⟩⟩
    · rw [hπ]; exact Finsupp.ext fun i => a.comm t m _
    · rw [hπ]; exact Finsupp.ext fun i => a.rise _
    rw [← LinearMap.comp_apply, show j T ∘ₗ _ = Z.μ φ ∘ₗ j T from Finsupp.lhom_ext fun i f => by simp [hj, map_torus]]
    exact map_mem_boundaries_of_commute _ (fun _ => aug_comm _ b.comm) (Z.D_μ φ) k
  · have := Z.of_points (Q.map (j []) ⊔ (Z.D R).range).mkQ (fun x => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right ⟨x, rfl⟩))
      (fun y => ⟨_, cu.spans y, Set.forall_mem_image.2 fun i k => (Kron.eventually_isTest ((cu.isOpen i).mem_nhds k)).mono fun U u =>
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ⟨_, hQ.2 fun i' y n => by
          obtain rfl | ne := eq_or_ne i i'
          · simp [one_val u, mt (@u.3 y) n]
          · simp [ne], hj [] i (one R U)⟩)⟩) dx
    obtain ⟨_, ⟨f, q, rfl⟩, w, k, e⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 this)
    exact ⟨f, q, by simpa [← e] using k⟩
  rw [← f.sum_single, map_finsuppSum]
  refine sum_mem fun i _ => mem_of_levels (Q := N.comap (j S ∘ₗ Finsupp.lsingle i)) fun r ne u => ?_
  simpa [hj] using tor i _ (u.of_sub fun y e => not_not.1 fun n => ne (Eq.trans (Eq.symm e) (hQ.1 q i y n))) fun t m y => by
    have := congrArg (fun f => (f i).1 (t • y)) (fix t m)
    simp [hπ] at this
    simp [this]

theorem isExact [SecondCountableTopology X] {χ : G →* R} (hχ : ∀ σ ∈ S, χ σ = 1) (sp : ∀ i < m, ∀ y, Spans (y ∈ Z.Z ·) i ∅) {n c} (hc : (Z.site χ).IsCocycle n c) (le : n ≤ m + S.length)
    (tp : n = m + S.length → ∃ (ι : Type) (z : ι → Finset (Fin m) → V) (W : _), Z.Cubes S z W ∧
      ∀ i U, IsTest (W i) U → (∀ t ∈ S, ∀ y, t • y ∈ U ↔ y ∈ U) → torus (z i) S (c · U) = 0) : (Z.site χ).IsExact c := by
  obtain ⟨𝓕, _, con⟩ := h.contract
  obtain ⟨Δ, _, mem, ev, tr⟩ : ∃ Δ : Subgroup G, Δ.Normal ∧ (∀ σ ∈ S, σ ∈ Δ) ∧ (∀ δ ∈ Δ, ∀ᶠ γ in 𝓕, MulAut.conj γ δ ∈ gp S) ∧ ∀ δ ∈ Δ, χ δ = 1 := by
    refine ⟨.normalClosure {σ | σ ∈ S}, inferInstance, fun _ m => Subgroup.subset_normalClosure m, fun δ m => ?_,
      fun _ m => Subgroup.normalClosure_le_normal (N := χ.ker) hχ m⟩
    induction m using Subgroup.closure_induction with
    | mem t m => obtain ⟨σ, m', k⟩ := Group.mem_conjugatesOfSet_iff.1 m; obtain ⟨δ, rfl⟩ := isConj_iff.1 k; exact con σ m' δ
    | one => simp
    | mul _ _ _ _ a b => filter_upwards [a, b] with γ a b; rw [map_mul]; exact mul_mem a b
    | inv _ _ a => simpa only [map_inv, inv_mem_iff]
  have v := (Z.valid R).res Δ.subtype Δ.subtype_injective
  have co := ((Z.sys R).res Δ.subtype).isCo_of
  obtain ⟨κ, hκ⟩ : ∃ κ : Z.ClosedSupportChains R →ₗ[R] _, ∀ s f, κ (Z.gen s f) = ((Z.sys R).res Δ.subtype).of s f.1 :=
    Z.desc (fun s => (co.lin s).lm) (fun _ => Sys.of_nil) fun _ _ h => Sys.of_null h
  have κD : ∀ x, κ (Z.D R x) = d (κ x) := Z.ext (κ ∘ₗ Z.D R) (Sys.D _ ∘ₗ κ) fun s f => by simp [map_cob, hκ, v.d_of f.2]
  have κρ (δ) (m : δ ∈ Δ) : ∀ x, κ (Z.ρ R δ x) = κ x := Z.ext (κ ∘ₗ Z.ρ R δ) κ fun s f => by
    simp only [LinearMap.comp_apply, ρ_gen, hκ]; exact v.of_act ⟨δ, m⟩ f.2
  have κP (i) : ∀ x, κ (Z.P R i x) = Sys.scale _ (if · = i then 1 else 0) (κ x) := Z.ext (κ ∘ₗ Z.P R i) (Sys.scale _ _ ∘ₗ κ) fun s f => by
    simp [P, apply_ite κ, hκ, Sys.scale_apply _ (Sys.of_mem (sub_add_cancel _ _).symm), sub_eq_iff_eq_add]
  have up (x) (dx : d x = 0) : ∃ γ z, Z.D R z ∈ aug (Z.ρ R) S ∧ κ (Z.ρ R γ z) = x := by
    obtain ⟨x, rfl⟩ : x ∈ κ.range := Sys.Ch.ind (fun s a m => ⟨_, hκ s ⟨a, m⟩⟩) (fun _ _ => add_mem) x
    let E := event 𝓕 (Z.ρ R) (aug (Z.ρ R) S)
    have k := (((Z.sys R).res fun _ : Unit => 1).isCo_of).post (N := Z.ClosedSupportChains R ⧸ E) E.mkQ
    have k' : ((Z.sys R).res Δ.subtype).IsCo _ := ⟨k.1, k.2, k.3, fun δ s a m _ => (Submodule.Quotient.eq E).2 (by
      change Z.gen (s.map (δ.1 • ·)) (rep R X δ.1 ⟨a, m⟩) - Z.gen s ⟨a, m⟩ ∈ E
      rw [← ρ_gen]; generalize Z.gen (R := R) s _ = x
      exact (ev _ δ.2).mono fun γ k => by simpa using sub_mem_aug (ρ := Z.ρ R) k (Z.ρ R γ x))⟩
    have := Z.ext E.mkQ (_ ∘ₗ κ) (fun s f => (k'.desc_of f.2).symm.trans (congrArg _ (hκ s f).symm)) (Z.D R x)
    rw [LinearMap.comp_apply, κD, dx, map_zero] at this
    obtain ⟨γ, k⟩ := (mem_event.1 ((Submodule.Quotient.mk_eq_zero E).1 this)).exists
    exact ⟨γ⁻¹, Z.ρ R γ x, by rwa [D_ρ], by simp⟩
  have ex (i : ℕ) (lt : i < n) : ExactAt ((Z.sys R).res Δ.subtype).Ch i := fun x deg dx => by
    obtain ⟨γ, z, dz, rfl⟩ := up x dx
    have : boundariesSupAugmentation (Z.ρ R) (Z.D R) S ≤ (Sys.D _).range.comap (κ ∘ₗ Z.ρ R γ) := sup_le (by rintro _ ⟨x, rfl⟩; simp [← D_ρ, κD])
      (aug_le_iff.2 fun t m x => ⟨0, by simp [← κρ _ (‹Δ.Normal›.conj_mem t (mem t m) γ) (Z.ρ R γ x)]⟩)
    simpa [ρ_P, κP, Sys.scale_apply _ deg] using this (h.low nil sp (n := i) (by omega) dz)
  have di (s) : IsDist .univ (c s) := hc.dist s trivial
  have inv (γ : G) : χ γ⁻¹ * χ γ = 1 := by simp [← map_mul]
  have eqv (γ : G) (s : List V) (a) (m : a ∈ SchwartzSubmodule R X) : integ (c (s.map (γ • ·))) (fun y => a (γ⁻¹ • y)) = χ γ⁻¹ * integ (c s) a := by
    rw [← integ_image (MulAction.surjective γ), ← smul_eq_mul, ← integ_mul_left (di s).empty m]
    simp only [inv_smul_smul]
    exact integ_congr m fun U u _ => by rw [← hc.sym _ ⟨γ, rfl⟩ s U trivial u, ← mul_assoc, inv, one_mul]
  have cl (s a) (m : a ∈ SchwartzSubmodule R X) : cob (fun t => integ (c t) a) s = 0 := by
    rw [← integ_cob (fun t _ => di t) m]; exact integ_eq_zero m fun U u _ => hc.closed s U trivial u
  have dg (s : List V) (a : X → R) : (if s.length = n + 1 then integ (c s) a else 0) = integ (c s) a := ite_eq_left_iff.2 fun l => by simp [hc.deg s l, integ]
  have on (s) {O U} (u : IsTest O U) : integ (c s) (one R U).1 = c s U := by rw [one_val u, integ_ite (di s).empty]; simp
  have ic : ((Z.sys R).res Δ.subtype).IsCo fun s a => integ (c s) a := ⟨by simp [hc.nil, integ],
    fun s => ⟨fun _ a _ b => integ_add (di s) a b, fun r _ a => integ_smul (di s) a r⟩,
    fun s a m z => integ_eq_zero m fun U u k => hc.supp s U trivial u (Set.disjoint_left.2 fun y a b => k a (z y b)),
    fun δ s a m _ => (eqv δ s a m).trans (by rw [tr _ (inv_mem δ.2), one_mul])⟩
  have kill (x) (dx : d x = 0) : ((Z.sys R).res Δ.subtype).desc (fun s a => integ (c s) a) x = 0 := by
    obtain ⟨γ, x, dz, rfl⟩ := up x dx
    rw [← LinearMap.comp_apply]
    have hq (s f) : (((Z.sys R).res Δ.subtype).desc (fun s a => integ (c s) a) ∘ₗ κ) (Z.gen s f) = integ (c s) f.1 := by
      rw [LinearMap.comp_apply, hκ, ic.desc_of f.2]
    generalize ((Z.sys R).res Δ.subtype).desc (fun s a => integ (c s) a) ∘ₗ κ = q at hq ⊢
    have qρ (γ) : ∀ x, q (Z.ρ R γ x) = χ γ⁻¹ * q x := Z.ext (q ∘ₗ Z.ρ R γ) (χ γ⁻¹ • q) fun s f => by simp [hq]; exact eqv γ s _ f.2
    have b : boundariesSupAugmentation (Z.ρ R) (Z.D R) S ≤ q.ker := sup_le (by rintro _ ⟨x, rfl⟩; exact Z.ext (q ∘ₗ Z.D R) 0 (fun s f => by simp [map_cob, hq, cl s _ f.2]) x)
      (aug_le_iff.2 fun t m x => by simp [qρ, tr _ (inv_mem (mem t m))])
    rw [qρ, Z.ext q (q ∘ₗ Z.P R n) fun s f => by simp only [LinearMap.comp_apply, P, cut_gen, apply_ite q, hq, map_zero]; norm_cast; rw [dg]]
    refine mul_eq_zero_of_right _ ?_
    obtain rfl | lt := le.eq_or_lt
    · obtain ⟨ι, z, W, cu, k⟩ := tp rfl
      exact h.top nil cu b (fun i U u f => by simpa only [LinearMap.mem_ker, map_torus, hq, on _ u] using k i U u f) dz
    · exact b (h.low nil sp (by omega) dz)
  obtain _ | n := n
  · refine ⟨fun _ _ => 0, ⟨rfl, fun _ _ => .zero, by simp, by simp⟩, fun s U _ u => ?_⟩
    by_cases l : s.length = 1
    · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 l
      rw [← on _ u, ← ic.desc_of (one R U).2, kill _ (by simp [v.d_of (one R U).2, ArtinSoluble.Z.K.cob_cons])]; simp
    · simp [hc.deg s l]
  let σ : Representation R G R := ⟨⟨fun γ => .mulLeft R (χ γ⁻¹), by ext; simp⟩, fun _ _ => by ext; simp [mul_comm]⟩
  obtain ⟨b, hb, e⟩ := Sys.IsCocycle.rigid (Φ := Z.sys R) (σ := σ) (S := ⊤) (g := n) (c := fun s a => integ (c s) a) (by simp)
    ⟨⟨fun _ _ => rfl, fun t _ => ic.lin t, fun γ t _ => eqv γ t, by simp, fun s t k _ a m z => ic.null t a m fun y m => z y (Z.mono k m)⟩, fun _ t _ _ => cl t⟩
    (Z.valid R) (fun s _ => Bd.Loc.projective_schwartz_quotient_vanish _) Δ (fun γ m r _ => by simp [σ, tr _ (inv_mem m)]) (fun i _ => ex i (by omega)) (by simpa only [dg] using kill)
  refine ⟨fun s U => if s.length = n + 1 then b s (one R U).1 else 0, ⟨rfl, fun s _ U W u w d => ?_, fun s U _ u d => ?_, ?_⟩, fun s U _ u => ?_⟩
  · split_ifs with l
    · rw [one_dist U W u w d]; exact (hb.lin s l).add _ (one R U).2 _ (one R W).2
    · simp
  · exact ite_eq_right_iff.2 fun l => hb.null s s (.refl _) l _ (one R U).2 fun y m => by rw [one_val u]; exact if_neg (Set.disjoint_right.1 d m)
  · rintro _ ⟨γ, rfl⟩ s U - u
    simp only [List.length_map]; split_ifs with l
    swap; simp
    have : (one R ((γ • ·) '' U)).1 = (Z.sys R).ρ γ (one R U).1 := by
      rw [one_val u, one_val (Bd.Loc.test_image (isHomeomorph_smul γ) u)]; simp [sys, smul_eq_iff_eq_inv_smul]
    rw [this]; refine (congrArg _ (hb.eqv γ s l _ (one R U).2)).trans ?_
    simp [σ, ← mul_assoc, ← map_mul]
  by_cases l : s.length = n + 2
  · rw [← on s u, e s l _ (one R U).2]; exact cob_congr fun t _ _ => (if_pos (by omega)).symm
  · rw [hc.deg s l, eq_comm]; exact cob_mem (S := (⊥ : AddSubgroup _)) fun t _ _ => if_neg (by omega)

end ArtinAllFields.EF.Op.StandardFlagCohomology.Supp.Series
