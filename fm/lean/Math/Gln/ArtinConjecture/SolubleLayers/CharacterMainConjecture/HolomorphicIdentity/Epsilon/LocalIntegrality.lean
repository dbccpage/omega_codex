import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDuality
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.HodgeStarRatio
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local.BlochKatoSubspaces
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
open PadicHodge (Qp Γ epsL)
open Rec Function
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {A : Ab K 𝒢} {X Λ₀ Λ N 𝔽 : Type} [CommRing Λ₀] [CommRing Λ] [Fintype N] [DecidableEq N] [Field 𝔽]

theorem exists_smooth {ψ : Rec.Char p 𝒢} {k} (h : ∃ a ≠ 0, smooth (ψ.on A.art) k a ≠ 1) :
    ∃ f ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), f ψ ≠ 0 ∧ ∀ ψ, f ψ ≠ 0 → ∃ a ≠ 0, smooth (ψ.on A.art) k a ≠ 1 := by
  obtain ⟨a, a0, h⟩ := h
  have e (ψ : Rec.Char p 𝒢) : smooth (ψ.on A.art) k a = 1 ↔ ψ.toC (A.art (.mk0 a a0)) - algChar k a = 0 := by
    rw [smooth, div_eq_one_iff_eq (LF.algChar_ne k a0), Ops.on_unit _ _ a0, sub_eq_zero]
  by_cases n : ‖algChar k a‖ ≤ 1
  · refine ⟨_, sub_mem (iwasawaFunctionRing₂.toC_mem_iwasawa (A.art (.mk0 a a0))) (iwasawaFunctionRing₂.const_mem (c := algChar k a) ⟨(CompletedUnramifiedField p K).prod_mem fun τ _ => ?_, n⟩), mt (e ψ).2 h, fun ψ h => ⟨a, a0, mt (e ψ).1 h⟩⟩
    obtain ⟨j, e | e⟩ := (k τ).eq_nat_or_neg <;> simp only [e, zpow_neg, zpow_natCast]
    exacts [pow_mem (LF.emb_mem_Wf τ a) _, inv_mem_Wf (pow_mem (LF.emb_mem_Wf τ a) _)]
  · exact ⟨1, one_mem _, one_ne_zero, fun ψ _ => ⟨a, a0, fun h => n (by rw [← sub_eq_zero.1 ((e ψ).1 h), Char.norm_toC])⟩⟩

variable (A X Λ₀ Λ N) in
structure Dat where
  φ : X → Λ →+* ℂ_[p]
  y : X → Λ₀ →+* Qp p
  j : Λ₀ →+* Λ
  hj : ∀ ξ a, φ ξ (j a) = algebraMap (Qp p) _ (y ξ a)
  ψ : X → Rec.Char p 𝒢
  μ : X → Γ p → (Qp p)ˣ
  loc : ∀ ξ, Loc10.IsLoc A (ψ ξ) (μ ξ)
  lift : ∀ f : iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K), ∃ c, ∀ ξ, φ ξ c = f.1 (ψ ξ)
  x : N → Γ p
  mem : ∀ n, x n ∈ K.fixingSubgroup
  r : N → Λ₀
  u : Γ p → N → Λ₀
  u_x : ∀ n, u (x n) = Pi.single n 1
  two : ∀ g : K.fixingSubgroup, ∃ w, ∀ ξ, y ξ (r ⬝ᵥ w) = μ ξ g - epsL g.1
  iff : ∀ ξ h, h ∈ P.Z1 K.fixingSubgroup (P.ofChar (μ ξ)) ↔ y ξ ∘ r ⬝ᵥ h ∘ x = 0 ∧ ∀ g ∈ K.fixingSubgroup, h g = y ξ ∘ u g ⬝ᵥ h ∘ x

namespace Dat
variable (D : Dat A X Λ₀ Λ N) (z : P.Roots p) (U : Unif p K) {m m' : ℕ} (s : Fin m → Γ p) (s' : Fin m' → Γ p) {ξ : X} {h : Γ p → Qp p}

abbrev Z (ξ : X) := P.Z1 K.fixingSubgroup (P.ofChar (D.μ ξ))
def co (h : Γ p → Qp p) (n : N) : ℂ_[p] := algebraMap (Qp p) _ (h (D.x n))
def cb (ξ : X) (g : Γ p) : Qp p := D.μ ξ g - 1

theorem coboundary_mem_B1 (ξ) : D.cb ξ ∈ P.B1 K.fixingSubgroup (P.ofChar (D.μ ξ)) := ⟨1, fun _ _ => by rw [Loc.ofChar_eq, mul_one]; rfl⟩
theorem cb_mem_Z (ξ) : D.cb ξ ∈ D.Z ξ := Loc.B1_le (Loc10.isChar (D.loc ξ)) (D.coboundary_mem_B1 ξ)
theorem coboundary_eq_toC_sub_one (g : K.fixingSubgroup) : algebraMap (Qp p) _ (D.cb ξ g) = (D.ψ ξ).toC (A.gal g) - 1 := by rw [cb, map_sub, map_one, D.loc]; rfl
theorem dot (v) : D.φ ξ ∘ D.j ∘ v ⬝ᵥ D.co h = algebraMap (Qp p) _ (D.y ξ ∘ v ⬝ᵥ h ∘ D.x) := by
  rw [RingHom.map_dotProduct]; exact congrArg₂ _ (funext fun _ => D.hj ..) rfl
theorem r_co (m : h ∈ D.Z ξ) : D.φ ξ ∘ D.j ∘ D.r ⬝ᵥ D.co h = 0 := by rw [dot, ((D.iff ξ h).1 m).1, map_zero]
theorem co_u (m : h ∈ D.Z ξ) {g} (k : g ∈ K.fixingSubgroup) : D.co h ⬝ᵥ D.φ ξ ∘ D.j ∘ D.u g = algebraMap (Qp p) _ (h g) := by
  rw [dotProduct_comm, dot, ← ((D.iff ξ h).1 m).2 g k]

structure Reg (ξ : X) : Prop where
  wt : ∀ l, ∃ j : ℕ, P.wt (D.μ ξ) (s' l) = -j
  ind : ∀ i, ∃ h ∈ D.Z ξ, ∀ l, expStar z (D.μ ξ) (s' l) h = 0 ↔ l ≠ i

structure Pt where
  ξ : X
  k : Emb p K → ℤ
  c : Fin m → Γ p → Qp p
  Ω : Fin m → ℂ_[p]
  γ : ℂ_[p]
  V : Fin m' → N → ℂ_[p]
  reg : D.Reg z s' ξ
  exp : ∀ j, IsExpAt z K.fixingSubgroup (D.μ ξ) (s j) (c j) (Ω j)
  crit : Loc10.Crit A z U s s' (D.ψ ξ) k (fun j g => algebraMap (Qp p) _ (c j g) / Ω j) γ
  star : ∀ l, ∀ h ∈ D.Z ξ, V l ⬝ᵥ D.co h = expStar z (D.μ ξ) (s' l) h

variable {D z U s s'}

theorem Reg.exists_pt (reg : D.Reg z s' ξ) {k} (w : HasIntegerWeights ((D.ψ ξ).on A.art) k) (pos : ∀ j, 1 ≤ k (Rec.emb K (s j)))
    (sm : ∃ a ≠ 0, smooth ((D.ψ ξ).on A.art) k a ≠ 1) (ne : gammaStar z U ((D.ψ ξ).on A.art) k ≠ 0) : ∃ q : D.Pt z U s s', q.ξ = ξ ∧ q.k = k := by
  classical
  have o := K.fixingSubgroup_isOpen
  have ch := Loc10.isChar (D.loc ξ)
  have wt := (A.hasWts_iff (D.loc ξ)).1 w
  choose n hn using fun j => Int.le.dest (pos j)
  choose c Ω e using fun j => exists_isExpAt z A.odd o ch (s := s j) (j := n j) (by rw [wt, ← hn]; simp [add_comm])
  choose L ω _ L0 hL using fun l => expStar_linear z A.odd o ch (reg.wt l).choose_spec
  refine ⟨⟨ξ, k, c, Ω, _, fun l n => algebraMap (Qp p) _ (L l fun g => D.y ξ (D.u g n)) / ω l, reg, e,
    ⟨⟨w, fun j => ?_⟩, fun l => ?_, sm, rfl, mul_ne_zero (zpow_ne_zero _ (by simp)) ne⟩, fun l h m => ?_⟩, rfl, rfl⟩
  · obtain ⟨a, n, x, y, e1, e2, e3, e4, e5, e6, e7⟩ := e j
    have : P.wt (fun g => if g ∈ K.fixingSubgroup then D.μ ξ g else 1) (s j) = P.wt (D.μ ξ) (s j) := P.wt_congr o fun _ h => if_pos h
    refine ⟨pos j, _, c j, Ω j, fun g => ?_, this.trans (wt _), ⟨a, n, x, y, e1, this.trans e2, e3, e4, e5, e6, fun g m => by simpa only [if_pos m] using e7 g m⟩, fun _ _ => rfl⟩
    rw [Ab.toGal]; split_ifs with m
    exacts [congrArg _ (D.loc ξ ⟨g, m⟩), rfl]
  · obtain ⟨j, e⟩ := reg.wt l
    have : k (Rec.emb K (s' l)) = -j := mod_cast (wt _).symm.trans e
    omega
  have := L0 l (h - ∑ n, h (D.x n) • fun g => D.y ξ (D.u g n)) (Loc.mem_B1 fun g k => by simp [((D.iff ξ h).1 m).2 g k, dotProduct, mul_comm])
  rw [map_sub, sub_eq_zero] at this
  rw [hL l h m, this, PadicComplex.coe_eq, map_sum, map_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun n _ => by rw [(L l).map_smul, smul_eq_mul, map_mul, co]; ring

namespace Pt
variable (q : D.Pt z U s s')

def E (j : Fin m) : N → ℂ_[p] := (q.Ω j)⁻¹ • D.co (q.c j)
def CoboundaryExtendedFamily := Option.elim' (D.co (D.cb q.ξ)) q.E
def RelationExtendedFamily := Option.elim' (D.φ q.ξ ∘ D.j ∘ D.r) q.V

theorem c_mem (j) : q.c j ∈ D.Z q.ξ := (q.exp j).mem z A.odd K.fixingSubgroup_isOpen (Loc10.isChar (D.loc _))
theorem E_u (j) {g} (k : g ∈ K.fixingSubgroup) : q.E j ⬝ᵥ D.φ q.ξ ∘ D.j ∘ D.u g = algebraMap (Qp p) _ (q.c j g) / q.Ω j := by
  rw [E, smul_dotProduct, D.co_u (q.c_mem j) k, div_eq_inv_mul]; rfl
theorem pl_E_eq_det (g : Fin m → Rec.comm K) :
    pl q.E (fun j => D.φ q.ξ ∘ D.j ∘ D.u (g j)) = (Matrix.of fun i j => algebraMap (Qp p) _ (q.c i (g j)) / q.Ω i).det :=
  congrArg Matrix.det (Matrix.ext fun _ _ => q.E_u _ (Ops.toGal_comm A 1 _).1)
theorem pl_eq_det_expStar {h : Fin m' → _} (m : ∀ j, h j ∈ D.Z q.ξ) : pl q.V (fun j => D.co (h j)) = (Matrix.of fun i j => expStar z (D.μ q.ξ) (s' i) (h j)).det :=
  congrArg Matrix.det (Matrix.ext fun _ _ => q.star _ _ (m _))
theorem b_u (g : Rec.comm K) : D.co (D.cb q.ξ) ⬝ᵥ D.φ q.ξ ∘ D.j ∘ D.u g = 0 := by
  obtain ⟨m, e⟩ := Ops.toGal_comm A (D.ψ q.ξ) g
  rw [D.co_u (D.cb_mem_Z _) m, D.coboundary_eq_toC_sub_one ⟨_, m⟩, ← UnitDeterminants.toGal_eq, e]; exact sub_self _

theorem kill {v} (H : ∀ h ∈ D.Z q.ξ, (∀ g (j : ℕ), P.wt (D.μ q.ξ) g = -j → expStar z (D.μ q.ξ) g h = 0) → v ⬝ᵥ D.co h = 0) : ∀ a, v ⬝ᵥ q.CoboundaryExtendedFamily a = 0
  | none => H _ (D.cb_mem_Z _) fun g j w => by
    obtain ⟨L, ω, -, L0, hL⟩ := expStar_linear z A.odd K.fixingSubgroup_isOpen (Loc10.isChar (D.loc _)) w
    rw [hL _ (D.cb_mem_Z _), L0 _ (D.coboundary_mem_B1 _)]; exact zero_div _
  | some j => (dotProduct_smul (q.Ω j)⁻¹ _ _).trans (smul_eq_zero_of_right _ (H _ (q.c_mem j) fun _ _ =>
    (q.exp j).expStar z A.odd K.fixingSubgroup_isOpen (Loc10.isChar (D.loc _))))

theorem V_kill (m : h ∈ D.Z q.ξ) (H : ∀ l, expStar z (D.μ q.ξ) (s' l) h = 0) : ∀ b, q.RelationExtendedFamily b ⬝ᵥ D.co h = 0
  | none => D.r_co m
  | some l => (q.star l h m).trans (H l)

theorem zero (a b) : q.RelationExtendedFamily b ⬝ᵥ q.CoboundaryExtendedFamily a = 0 := q.kill (fun _ m H => q.V_kill m (fun l => (q.reg.wt l).elim (H _)) b) a

theorem wedge {e ρ} (st : Star e q.CoboundaryExtendedFamily q.RelationExtendedFamily ρ) {c : Fin m → _} {Ω : Fin m → _} (ex : ∀ j, IsExpAt z K.fixingSubgroup (D.μ q.ξ) (s j) (c j) (Ω j))
    {h : Fin m' → _} (mem : ∀ j, h j ∈ D.Z q.ξ) (w) :
    (∏ j, (Ω j)⁻¹) * wd e (Option.elim' (D.co (D.cb q.ξ)) fun j => D.co (c j)) (Option.elim' w fun j => D.co (h j)) =
      ρ * ((Matrix.of fun i j => expStar z (D.μ q.ξ) (s' i) (h j)).det * D.φ q.ξ ∘ D.j ∘ D.r ⬝ᵥ w) := by
  choose a a0 ha b hb using fun j => ((ex j).iff z A.odd K.fixingSubgroup_isOpen (Loc10.isChar (D.loc _))).1 (q.exp j)
  rw [← q.pl_eq_det_expStar mem, ← pl_option_elim_eq_mul_dotProduct _ _ fun j => D.r_co (mem j), ← RelationExtendedFamily, ← st.left, ← wd_rows (c := fun j => (q.Ω j)⁻¹ * algebraMap (Qp p) _ (b j)), CoboundaryExtendedFamily]
  congr 2; ext j n
  have : q.c j (D.x n) = _ + a j * c j (D.x n) := eq_add_of_sub_eq (hb j _ (D.mem n))
  have a0 := inv_mul_cancel₀ ((map_ne_zero (algebraMap (Qp p) ℂ_[p])).2 (a0 j))
  simp only [E, Pi.smul_apply, smul_eq_mul, co, cb, this, ha, Loc.ofChar_eq, PadicComplex.coe_eq, map_add, map_sub, map_mul, map_one]
  linear_combination -(Ω j)⁻¹ * algebraMap (Qp p) _ (c j (D.x n)) * a0

variable (hm : 0 < m) (hm' : 0 < m')
include hm hm'

theorem cover : ∃ a b, Loc10.den A (A.gal a) (A.gal b) (D.ψ q.ξ) ≠ 0 := by
  have key {η : Rec.Char p 𝒢} {l} (w : HasIntegerWeights (η.on A.art) l) (g) (n : q.k (Rec.emb K g) ≠ l (Rec.emb K g)) : ∃ a, (D.ψ q.ξ).toC (A.gal a) - η.toC (A.gal a) ≠ 0 := by
    contrapose! n
    obtain rfl := IwasawaFamilies.toC_ext (A.gal_surj.forall.2 fun a => sub_eq_zero.1 (n a))
    exact mod_cast ((A.hasWts_iff (D.loc _)).1 q.crit.exps.wts g).symm.trans ((A.hasWts_iff (D.loc _)).1 w g)
  obtain ⟨a, ha⟩ := key (A.hasIntegerWeights_of_finite .one) _ (one_pos.trans_le (q.crit.exps.exp ⟨0, hm⟩).1).ne'
  obtain ⟨b, hb⟩ := key A.hasIntegerWeights_eps _ ((q.crit.off ⟨0, hm'⟩).trans_lt one_pos).ne
  exact ⟨a, b, mul_ne_zero (by rwa [IwasawaFamilies.toC_one] at ha) hb⟩
end Pt

variable (D) in
theorem exists_den (b) : ∃ w, ∀ ξ a, Loc10.den A (A.gal a) (A.gal b) (D.ψ ξ) = D.co (D.cb ξ) ⬝ᵥ D.φ ξ ∘ D.j ∘ D.u a * D.φ ξ (D.j ∘ D.r ⬝ᵥ D.j ∘ w) :=
  (D.two b).imp fun w h ξ a => by rw [D.co_u (D.cb_mem_Z _) a.2, coboundary_eq_toC_sub_one, ← RingHom.map_dotProduct, D.hj, h, map_sub, D.loc, ← A.eps_gal]; rfl

variable (hm : 0 < m) (hm' : 0 < m') (bij : Bijective (Sum.elim (Rec.emb K ∘ s) (Rec.emb K ∘ s'))) (e : Option (Fin m) ⊕ Option (Fin m') ≃ N)
include hm hm' bij

theorem Pt.exists_ratio (q : D.Pt z U s s') : ∃ ρ, Star e q.CoboundaryExtendedFamily q.RelationExtendedFamily ρ := by
  obtain ⟨a, b, d⟩ := q.cover hm hm'
  obtain ⟨w, hw⟩ := D.exists_den b
  choose h mem H using q.reg.ind
  have n : (Matrix.of fun i j => expStar z (D.μ q.ξ) (s' i) (h j)).det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular (by exact fun i j l => (H j i).2 l.ne')]; exact Finset.prod_ne_zero_iff.2 fun i _ e => (H i i).1 e rfl
  obtain ⟨C, n', R⟩ := Loc10.star_of_exp A z U hm hm' bij
  obtain ⟨T, _, x, y, F, R⟩ := R (A.gal a) (A.gal b)
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ((R _ _ _ _ _ (D.loc _) q.crit d h mem).symm.trans_ne (mul_ne_zero (pow_ne_zero _ d) n)))
  rw [hw, mul_ne_zero_iff, RingHom.map_dotProduct] at d
  exact exists_star e q.zero ((pl_option_elim_eq_mul_dotProduct _ _ fun j => q.b_u (x t j)).trans_ne (mul_ne_zero ((q.pl_E_eq_det _).trans_ne (right_ne_zero_of_mul (left_ne_zero_of_mul ht))) d.1))
    ((pl_option_elim_eq_mul_dotProduct _ _ fun j => D.r_co (mem j)).trans_ne (mul_ne_zero ((q.pl_eq_det_expStar mem).trans_ne n) d.2))

variable {d : K.fixingSubgroup × K.fixingSubgroup → Λ} (hd : ∀ ξ c, D.φ ξ (d c) = Loc10.den A (A.gal c.1) (A.gal c.2) (D.ψ ξ)) {tw : Λ →+* 𝔽}
  {x : Option (Fin m') → N → 𝔽} {e}
include hd

theorem intg {Y : Type} {q : Y → D.Pt z U s s'} {ρ : Y → ℂ_[p]} (st : ∀ y, Star e (q y).CoboundaryExtendedFamily (q y).RelationExtendedFamily (ρ y))
    (g : Gen (fun y => D.φ (q y).ξ) (fun y => (q y).CoboundaryExtendedFamily) (fun y => (q y).RelationExtendedFamily) d tw x) :
    (∃ C ≠ 0, IsIntegralFunction (fun y => D.φ (q y).ξ) fun y => C * ((q y).γ * ρ y)) ∧ ∃ C ≠ 0, IsIntegralFunction (fun y => D.φ (q y).ξ) fun y => C * ((q y).γ * ρ y)⁻¹ := by
  choose L hL using D.lift
  choose w hw using D.exists_den
  obtain ⟨b, hb⟩ : ∃ b : N → Λ, ∀ ξ, D.co (D.cb ξ) = D.φ ξ ∘ b := ⟨fun n => L ⟨_, iwasawaFunctionRing₂.toC_mem_iwasawa (A.gal ⟨_, D.mem n⟩)⟩ - 1,
    fun ξ => funext fun n => by rw [comp, map_sub, map_one, hL]; exact D.coboundary_eq_toC_sub_one ⟨_, D.mem n⟩⟩
  simp only [Pt.CoboundaryExtendedFamily, Pt.RelationExtendedFamily, hb] at st g
  have dd (y c) : D.φ (q y).ξ (d c) = D.φ (q y).ξ (b ⬝ᵥ D.j ∘ D.u c.1) * D.φ (q y).ξ (D.j ∘ D.r ⬝ᵥ D.j ∘ w c.2) := by rw [hd, hw, hb, ← RingHom.map_dotProduct]
  constructor
  · obtain ⟨C, n, R⟩ := Loc10.exp_of_star A z U hm hm' bij
    refine exists_isIntegralFunction_mul (n := n) (C := C) dd g st fun c I => ?_
    obtain ⟨T, _, h, F, int, R⟩ := R (A.gal c.1) (A.gal c.2) fun l => ⟨c.1.1 * D.x (I l) * c.1.1⁻¹ * (D.x (I l))⁻¹, Subgroup.commutator_mem_commutator c.1.2 (D.mem _)⟩
    obtain ⟨H, hH⟩ : ∃ H : T → Fin m' → N → Λ, ∀ ξ t j, D.φ ξ ∘ H t j = D.co (h t j (D.ψ ξ)) := ⟨fun t j n => L ⟨_, (int t j).mem (D.x n)⟩, fun _ _ _ => funext fun _ => hL ..⟩
    refine ⟨T, ‹_›, fun t => L (F t), H, fun y => ?_⟩
    have mem (t j) := (int t j).memCocyclesOfIsLoc (D.loc (q y).ξ)
    simp only [hH, hL, hd, (q y).pl_eq_det_expStar (mem _)]
    refine fun d0 => ⟨fun t j => D.r_co (mem t j), .trans (congrArg (_ * Matrix.det ·) (Matrix.ext fun j l => ?_)) (R _ _ _ _ _ (D.loc _) (q y).crit d0)⟩
    refine .trans ?_ (UnitDeterminants.apply_comm ((q y).crit.exps.exp j).isCocycle c.1.2 (D.mem (I l))).symm
    rw [Matrix.of_apply, RingHom.map_dotProduct, ← comp_apply (f := D.φ _) (g := b), ← hb, D.co_u (D.cb_mem_Z _) c.1.2, (q y).E_u _ c.1.2, UnitDeterminants.cb, UnitDeterminants.cb,
      UnitDeterminants.toGal_eq c.1.2, UnitDeterminants.toGal_eq (D.mem _), ← D.coboundary_eq_toC_sub_one, ← D.coboundary_eq_toC_sub_one]
    simp only [Pt.E, Pi.smul_apply, smul_eq_mul, co]; ring
  obtain ⟨C, n, R⟩ := Loc10.star_of_exp A z U hm hm' bij
  refine exists_isIntegralFunction_mul_inv (n := n) (C := C) dd g st fun c I => ?_
  obtain ⟨T, _, g, g', F, R⟩ := R (A.gal c.1) (A.gal c.2)
  obtain ⟨f, hf⟩ : ∃ f : Fin m' → N → Λ₀, ∀ l, f l = Pi.single (I l) (D.r ⬝ᵥ w c.2) - D.r (I l) • w c.2 := ⟨_, fun _ => rfl⟩
  refine ⟨T, ‹_›, fun t => L (F t) * ∏ l, D.j (D.u (g' t l) ⬝ᵥ f l), fun t j => D.j ∘ D.u (g t j), fun y => ?_⟩
  have mem (l) : (fun g => D.y (q y).ξ (D.u g ⬝ᵥ f l)) ∈ D.Z (q y).ξ := by
    rw [D.iff, show (fun g => D.y (q y).ξ (D.u g ⬝ᵥ f l)) ∘ D.x = D.y (q y).ξ ∘ f l by ext; simp [D.u_x]]
    refine ⟨?_, fun _ _ => RingHom.map_dotProduct ..⟩
    rw [← RingHom.map_dotProduct, hf]; simp
  simp only [← hb, hd, map_mul, map_prod, hL, (q y).pl_E_eq_det, ← D.j.map_dotProduct, comp_apply, D.hj]
  refine fun d0 => ⟨fun _ _ => (q y).b_u _, ?_⟩
  rw [mul_right_comm, mul_inv_eq_iff_eq_mul₀ (q y).crit.ne, mul_right_comm C]
  refine .trans (congrArg (_ * Matrix.det ·) (Matrix.ext fun j l => .trans ?_ ((q y).star j _ (mem l))))
    ((R _ _ _ _ _ (D.loc _) (q y).crit d0 _ mem).trans (congrArg _ (Finset.sum_congr rfl fun _ _ => mul_right_comm ..)))
  rw [show D.co (fun g => D.y (q y).ξ (D.u g ⬝ᵥ f l)) = Pi.single (I l) (algebraMap (Qp p) _ (D.y (q y).ξ (D.r ⬝ᵥ w c.2))) -
      algebraMap (Qp p) ℂ_[p] (D.y (q y).ξ (D.r (I l))) • D.φ (q y).ξ ∘ D.j ∘ w c.2 by
    ext n; rw [co, D.u_x, single_dotProduct, hf]; by_cases h : n = I l <;> simp [h, D.hj, Algebra.smul_def (A := ℂ_[p])]]
  simp [mul_comm, Algebra.smul_def (A := ℂ_[p])]

omit bij in
theorem gen {S : Set X} (reg : ∀ ξ ∈ S, D.Reg z s' ξ) (q : D.Pt z U s s') (hq : q.ξ ∈ S) (hart : Hartogs tw d)
    (up : ∀ Φ, (∀ ξ ∈ S, P.wt (D.μ ξ) = P.wt (D.μ q.ξ) → ∀ v : _ → N → ℂ_[p],
      (∀ b, ∀ h ∈ D.Z ξ, (∀ g (j : ℕ), P.wt (D.μ ξ) g = -j → expStar z (D.μ ξ) g h = 0) → v b ⬝ᵥ D.co h = 0) → evalAtVectors (D.φ ξ) v Φ = 0) → evalAtVectors tw x Φ = 0)
    (down : ∀ ξ ∈ S, ∀ v : _ → N → ℂ_[p], (∀ h ∈ D.Z ξ, (∀ l, expStar z (D.μ ξ) (s' l) h = 0) → ∀ b, v b ⬝ᵥ D.co h = 0) → ∀ Φ, evalAtVectors tw x Φ = 0 → evalAtVectors (D.φ ξ) v Φ = 0) :
    Gen (fun y : {q : D.Pt z U s s' // q.ξ ∈ S} => D.φ y.1.ξ) (·.1.CoboundaryExtendedFamily) (·.1.RelationExtendedFamily) d tw x := by
  refine ⟨(·.1.zero), fun Φ H => ?_, fun y => down _ y.2 _ fun _ => y.1.V_kill, fun y => by simpa only [hd, Prod.exists] using y.1.cover hm hm', hart⟩
  obtain ⟨c, c0, fe⟩ := Loc10.gammaStar_mul A z U
  obtain ⟨f, f1, f2, f3⟩ := exists_smooth q.crit.smooth
  obtain ⟨g, g1, g2, g3⟩ := exists_smooth (fe _ _ q.crit.exps.wts q.crit.smooth (.inl (right_ne_zero_of_mul (q.crit.eq ▸ q.crit.ne)))).1
  obtain ⟨a, ha⟩ := D.lift ⟨_, mul_mem f1 (iwasawaFunctionRing₂.twist_mem g1 A.eps_mem (-1))⟩
  simp only [Pi.mul_apply, zpow_neg_one, ← div_eq_mul_inv] at ha
  rw [← mul_eq_zero_iff_left (mt (down _ hq _ (fun _ => q.V_kill) (.C a)) (by rw [evl_apply_C, ha]; exact mul_ne_zero f2 g2)), ← map_mul]
  refine up _ fun ξ m wt v hv => ?_
  rw [map_mul, evl_apply_C, ha, mul_eq_zero, or_iff_not_imp_left, mul_eq_zero, not_or]
  intro n
  have w := (A.hasWts_iff (D.loc ξ)).2 (wt ▸ (A.hasWts_iff (D.loc _)).1 q.crit.exps.wts)
  obtain ⟨r, rfl, -⟩ := (reg ξ m).exists_pt w (fun j => (q.crit.exps.exp j).1) (f3 _ n.1)
    (left_ne_zero_of_mul (left_ne_zero_of_mul ((fe _ _ w (f3 _ n.1) (.inr (g3 _ n.2))).2.trans_ne c0)))
  exact H ⟨r, m⟩ v fun a b => r.kill (hv b) a

end Dat
end ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
