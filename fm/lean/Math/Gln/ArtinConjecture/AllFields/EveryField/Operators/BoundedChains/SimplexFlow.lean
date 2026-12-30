import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.HeightsLatticeFlow
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.BarycentricSubdivision
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.BoundedChains
open _root_.ArtinAllFields.Cx Lc Filter Topology Function
open Ch (Vx)
open ArtinSoluble.Z.K (cob cob_map map_cob)
open Ch (GeneralLinearOver SubspaceFlagVertex)
variable {p N M : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [NumberField K] (X : Side p K) (P : Subgroup (GA K N))
local notation "𝔴" => part (wild p K)

theorem IsWildOfLevelInFrame.anti {M'} {g u : GA K N} (h : IsWildOfLevelInFrame p M' g u) (d : M ∣ M') : IsWildOfLevelInFrame p M g u := ⟨h.1, cong_anti d h.2⟩
theorem IsWildOfLevelInFrame.mul {g u u' : GA K N} (h : IsWildOfLevelInFrame p M g u) (k : IsWildOfLevelInFrame p M g u') : IsWildOfLevelInFrame p M g (u * u') :=
  ⟨by rw [map_mul, h.1, k.1], by simpa only [mul_assoc, mul_inv_cancel_left] using mul_mem h.2 k.2⟩
theorem IsWildOfLevelInFrame.conj {g u : GA K N} (h : IsWildOfLevelInFrame p M g u) (x) : IsWildOfLevelInFrame p M (x * g) (x * u * x⁻¹) :=
  ⟨by simpa only [inv_inv] using conj_wild h.1 x⁻¹, by simpa only [mul_assoc, mul_inv_rev, inv_mul_cancel_left] using h.2⟩

theorem lc_finite {Y : Type} {f : GA K N → Y} (h : IsLocallyConstant f) {C} (c : IsCompact C) : (f '' C).Finite :=
  have := isCompact_iff_compactSpace.1 c
  Set.image_eq_range f C ▸ (h.comp_continuous (continuous_subtype_val (p := (· ∈ C)))).range_finite

theorem lc_unif {Y : Type} {f : GA K N → Y} (h : IsLocallyConstant f) {C} (c : IsCompact C) : ∀ᶠ ξ in 𝓝 1, ∀ x ∈ C, f (x * ξ) = f x :=
  c.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(h.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, x), (h.comp_continuous continuous_snd).eventually_eq ((1 : GA K N), x)] with z a b
    exact a.trans ((congrArg f (mul_one x)).trans b.symm)

structure IsAdm (e : ℕ) (n : List (SubspaceFlagVertex K N) → GA K N → ListChains (SubspaceFlagVertex K N)) : Prop where
  cell : ∀ s, Cell P (n s)
  eqv : ∀ (γ : GeneralLinearOver K N) (s : List (SubspaceFlagVertex K N)) x, n (s.map (γ • ·)) (X.emb γ * x) = psh (γ • ·) (n s x)
  car : ∀ s x r, n s x r ≠ 0 → r.length = s.length + e ∧ ∀ j ∈ r, ∃ i ∈ s, i.fl = j.fl

def EventuallyMovesFlagLittle (M M' : ℕ) (n : ℕ → GA K N → ListChains (SubspaceFlagVertex K N)) : Prop := ∀ C, IsCompact C → ∀ V ∈ 𝓝 1, ∀ᶠ m in atTop, ∀ x ∈ C, ∀ r, n m x r ≠ 0 → ∀ j ∈ r,
  ∀ u, IsWildOfLevelInFrame p M' (X.emb j.g) u → (∀ i ∈ r, IsWildOfLevelInFrame p p (X.emb i.g) u) ∧ ∃ ξ ∈ V, ∃ b ∈ P, ∃ h ∈ P, IsWildOfLevelInFrame p M b h ∧ u * x * h = x * ξ ∧ n m (x * ξ) r = n m x r

structure IsPair (h D : ℕ → List (SubspaceFlagVertex K N) → GA K N → ListChains (SubspaceFlagVertex K N)) : Prop where
  adm : ∀ m, IsAdm X P 1 (h m)
  adm' : ∀ m, IsAdm X P 0 (D m)
  late : ∀ M ≠ 0, ∃ M' ≠ 0, ∀ s, EventuallyMovesFlagLittle X P M M' (h · s) ∧ EventuallyMovesFlagLittle X P M M' (D · s)
  zero : ∀ s x, D 0 s x = gen s
  eq : ∀ m s x, bd (h m s x) = D m s x - D (m + 1) s x - cob (h m · x) s

variable (ht : GA K N → ι → ℤ) (mv : GA K N → (ι → ℤ) → GeneralLinearOver K N)

def up (x : GA K N) (j : SubspaceFlagVertex K N) : SubspaceFlagVertex K N × (ι → ℤ) := (j, -ht ((X.emb j.g)⁻¹ * x))
def dn (x : GA K N) (v : SubspaceFlagVertex K N × (ι → ℤ)) : SubspaceFlagVertex K N := { v.1 with g := v.1.g * mv ((X.emb v.1.g)⁻¹ * x) (v.2 + ht ((X.emb v.1.g)⁻¹ * x)) }
def flow (n : List (SubspaceFlagVertex K N × (ι → ℤ)) → ListChains (SubspaceFlagVertex K N × (ι → ℤ))) (s : List (SubspaceFlagVertex K N)) (x : GA K N) : ListChains (SubspaceFlagVertex K N) := psh (dn X ht mv x) (n (s.map (up X ht x)))

namespace IsGeo
variable {P ht mv} {rep : GA K N ⧸ WildIntegralSubgroup p N K → GeneralLinearOver K N} {t : ι → ℤ} {a : (ι → ℤ) → ℕ → GA K N} (g : IsGeo p P rep t ht mv a) {Δ : Set (ι → ℤ)}
include g

theorem lc_up (s : List (SubspaceFlagVertex K N)) : IsLocallyConstant fun x => s.map (up X ht x) := by
  induction s with
  | nil => exact .const _
  | cons j s ih => exact (g.lc.comp_continuous (continuous_const_mul (X.emb j.g)⁻¹)).comp₂ ih fun μ l => (j, -μ) :: l

theorem isAdm {e n} (f : IsFlow t Δ e n) (m) : IsAdm X P e (flow X ht mv (n m)) where
  cell s := by
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, fun b h x => ?_⟩
    · have (v : SubspaceFlagVertex K N × (ι → ℤ)) : ∀ᶠ y in 𝓝 x, dn X ht mv y v = dn X ht mv x v := by
        have c := (continuous_const_mul (X.emb v.1.g)⁻¹).tendsto x
        filter_upwards [c.eventually (g.lc.eventually_eq _), c.eventually ((g.lc' (v.2 + ht ((X.emb v.1.g)⁻¹ * x))).eventually_eq _)] with y a b
        simp only [dn, a, b]
      filter_upwards [(g.lc_up X s).eventually_eq x, (n m (s.map (up X ht x))).support.eventually_all.2 fun r _ => r.finite_toSet.eventually_all.2 fun v _ => this v] with y a b
      rw [flow, flow, a, psh, psh, lin_eq, lin_eq]
      exact Finset.sum_congr rfl fun r m => by rw [List.map_congr_left (b r m)]
    · obtain ⟨β, k⟩ := g.right b h
      rw [flow, show up X ht (x * b) = Prod.map id (· + -β) ∘ up X ht x from funext fun j => Prod.ext rfl (by simp only [up, ← mul_assoc, k, neg_add]; rfl),
        ← List.map_map, f.nat, psh_psh, flow]
      congr 2 with v : 1
      simp only [comp_apply, dn, Prod.map_fst, Prod.map_snd, id, ← mul_assoc, k, add_add_add_comm _ (-β), neg_add_cancel, add_zero]
  eqv γ s x := by
    have k (j : SubspaceFlagVertex K N) : (X.emb (γ • j).g)⁻¹ * (X.emb γ * x) = (X.emb j.g)⁻¹ * x := by rw [show (γ • j).g = γ * j.g from rfl, map_mul]; group
    rw [flow, List.map_map, show up X ht (X.emb γ * x) ∘ (γ • ·) = Prod.map (γ • ·) (· + 0) ∘ up X ht x from funext fun j => by simp only [comp_apply, up, k, Prod.map, add_zero],
      ← List.map_map, f.nat, psh_psh, flow, psh_psh]
    congr 2 with v : 1
    simp only [comp_apply, dn, Prod.map_fst, Prod.map_snd, k, add_zero]
    exact Vx.ext (mul_assoc ..) rfl
  car s x r h := by
    obtain ⟨r, a, b⟩ := lin_supp h
    obtain ⟨l, c⟩ := f.car _ _ _ a
    rw [gen_supp b]
    exact ⟨by simpa using l, List.forall_mem_map.2 fun v m => ⟨v.1, by simpa [up] using c v m, rfl⟩⟩

theorem late (hr : ∀ z, (X.emb (rep z) : GA K N) = z) (fin : Δ.Finite) (ne : M ≠ 0) :
    ∃ M' ≠ 0, ∀ e n, IsFlow t Δ e n → ∀ s, EventuallyMovesFlagLittle X P M M' fun m => flow X ht mv (n m) s := by
  have c1 := isCompact_cong (p := 1) (K := K) (N := N)
  obtain ⟨M₁, n1, h1⟩ := exists_nr p c1 (NeZero.ne p)
  obtain ⟨M₂, n2, h2⟩ := exists_nr p (fin.image fun δ => 𝔴 (a δ 0)).isCompact n1
  obtain ⟨M₃, n3, dp, dM, d2⟩ : ∃ M₃ ≠ 0, p ∣ M₃ ∧ M ∣ M₃ ∧ M₂ ∣ M₃ :=
    ⟨p * (M * M₂), by simp [ne, n2, NeZero.ne p], by simp, (dvd_mul_right ..).mul_left _, (dvd_mul_left ..).mul_left _⟩
  obtain ⟨M', n', h3⟩ := exists_nr p c1 n3
  refine ⟨M', n', fun e n f s C c V hV => ?_⟩
  have lc := g.lc_up X s
  have W : ∀ᶠ ξ in 𝓝 1, ∀ x ∈ C, s.map (up X ht (x * ξ)) = s.map (up X ht x) := lc_unif lc c
  choose Ω fΩ sm using f.small
  filter_upwards [(lc_finite lc c).eventually_all.2 fun L _ => (sm L).and ((fΩ L).eventually_all.2 fun μ _ =>
    (g.small M₃ n3 dp μ _ (W.and (inter_mem hV (cong_nhds one_ne_zero)))).and
      (s.finite_toSet.eventually_all.2 fun j _ => g.far μ _ ((c.mul c1).image (continuous_const_mul (X.emb j.g)⁻¹))))] with m k x mx r nz
  obtain ⟨sm, k⟩ := k (s.map (up X ht x)) ⟨x, mx, rfl⟩
  let put (j : SubspaceFlagVertex K N) (z : GA K N ⧸ WildIntegralSubgroup p N K) : SubspaceFlagVertex K N := { j with g := j.g * rep ((X.emb j.g)⁻¹ • z) }
  have fr (j z) : (X.emb (put j z).g : GA K N) = z := by
    rw [map_mul, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, hr, smul_inv_smul]
  have far {σ} (h : n m (s.map (up X ht x)) σ ≠ 0) {ξ} (mξ : ξ ∈ cong 1 K N) : σ.map (dn X ht mv (x * ξ)) = σ.map fun v => put v.1 ↑(x * ξ * a (v.2 - m • t) m) :=
    List.map_congr_left fun v hv => by
      have := (k _ (sm σ h v hv).1).2 v.1 (by simpa [up] using (f.car _ _ _ h).2 v hv) _ ⟨_, Set.mul_mem_mul mx mξ, rfl⟩
      rw [sub_add_cancel] at this
      exact Vx.ext (congrArg (v.1.g * ·) (this.trans (congrArg (rep <| QuotientGroup.mk ·) (mul_assoc ..)))) rfl
  have far1 {σ} (h) := @far σ h 1 (one_mem _)
  simp only [mul_one] at far1
  obtain ⟨σ, hσ, eq⟩ := lin_supp nz
  replace eq := (gen_supp eq).trans (far1 hσ)
  intro j mj u nr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (eq ▸ mj)
  replace nr := h3 _ _ _ (QuotientGroup.eq.1 (fr _ _)) nr
  have all {u} (h : IsWildOfLevelInFrame p M₃ (x * a (v.2 - m • t) m) u) : ∀ i ∈ r, IsWildOfLevelInFrame p p (X.emb i.g) u := eq ▸ List.forall_mem_map.2 fun w hw =>
    h1 _ _ _ (QuotientGroup.eq.1 (fr _ _).symm) (h2 _ _ _ ⟨_, (sm σ hσ v hv).2 w hw, by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, g.rel, sub_sub_sub_cancel_right]⟩ (h.anti d2))
  have nr' := nr.conj x⁻¹
  rw [inv_mul_cancel_left, inv_inv] at nr'
  obtain ⟨h, mh, nh, same, mV, m1⟩ := (k _ (sm σ hσ v hv).1).1 _ nr'
  refine ⟨all nr, _, mV, _, g.mem _ m, h, mh, nh.anti dM, by group, ?_⟩
  have fix := all ((nr'.mul nh).conj x)
  generalize x⁻¹ * u * x * h = ξ at same m1 fix ⊢
  replace fix {j z} (m : put j z ∈ r) : (x * ξ * x⁻¹) • z = z := by
    have := part_mem_cong (wild p K) ((fix _ m).anti (one_dvd p)).2
    rw [mul_assoc] at this
    rw [← fr j z]; exact (QuotientGroup.eq.2 this).symm
  have mov (y : GA K N) : (↑(x * ξ * y) : GA K N ⧸ WildIntegralSubgroup p N K) = (x * ξ * x⁻¹) • ↑(x * y) := congrArg QuotientGroup.mk (show _ = x * ξ * x⁻¹ * (x * y) by group)
  rw [flow, flow, same x mx, psh, psh, lin_eq, lin_eq, Finset.sum_apply', Finset.sum_apply']
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [far (Finsupp.mem_support_iff.1 hσ) m1, far1 (Finsupp.mem_support_iff.1 hσ)]
  simp only [Finsupp.smul_apply, gen, Finsupp.single_apply, mov]
  refine congrArg _ (if_congr ⟨fun e => .trans (List.map_congr_left fun w hw => ?_) e, fun e => .trans (List.map_congr_left fun w hw => ?_) e⟩ rfl rfl) <;>
    have := fix (Eq.subst (motive := (_ ∈ ·)) e (List.mem_map_of_mem hw))
  exacts [congrArg _ (smul_left_cancel _ this).symm, congrArg _ this]

theorem exists_pair [Finite ι] (hr : ∀ z, (X.emb (rep z) : GA K N) = z) : ∃ h D, IsPair X P h D := by
  obtain ⟨Δ, D, h, fin, fD, fh, D0, e⟩ := exists_flow (I := SubspaceFlagVertex K N) t
  refine ⟨fun m => flow X ht mv (h m), fun m => flow X ht mv (D m), g.isAdm X fh, g.isAdm X fD,
    fun M ne => (g.late X hr fin ne).imp fun _ l => ⟨l.1, fun s => ⟨l.2 _ _ fh s, l.2 _ _ fD s⟩⟩,
    fun s x => ?_, fun m s x => by simp only [flow, ← psh_bd, e, map_sub, map_cob, cob_map]⟩
  simp only [flow, D0, psh_gen, List.map_map]
  exact congrArg _ (List.map_id'' (fun j => Vx.ext (by simp [dn, up, g.zero]) (by rfl)) _)

end ArtinAllFields.EF.Op.BoundedChains.IsGeo
