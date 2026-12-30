import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower.UniformLimits
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Tower.LatticeCosetPolynomials
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {U U' Z Z' : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]} {R : Subring ℂ_[p]} {L : Submodule ℤ (n × X.Φ → ℂ)}

namespace TowerAvatar
variable {x : n → Af k} {G G' : (n × X.Φ → ℂ) → ℂ} {c : Chart X.ι L}
variable (X) in
def pt (y : n → k) (a : n × X.Φ) : ℂ_[p] := X.Ω a.2 / X.ι (2 * π * Complex.I) * X.ι (star (emb X.Φ y a))

theorem tendsto_pt {w} (hw : w ∈ X.mult) (hx : x ∈ zeroAt {w}ᶜ) (y P) :
    Tendsto (fun u => MvPolynomial.eval₂Hom X.ι (pt X (y - u)) P) (fl X x) (𝓝 (MvPolynomial.eval₂Hom X.ι (pt X y) P)) := by
  simp only [MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval_map]
  refine ((MvPolynomial.continuous_eval _).tendsto _).comp (tendsto_pi_nhds.2 fun a => .const_mul _ ?_)
  obtain ⟨v, hv, -⟩ := existsUnique_induces X.ι (ComplexEmbedding.conjugate a.2.1)
  obtain ⟨e, ce, he, -⟩ := padicEmb_spec hv
  obtain ⟨f, cf, hf, z⟩ : ∃ f : Af k →+* ℂ_[p], Continuous f ∧ (∀ u, f (algebraMap k _ u) = X.ι (star (a.2.1 u))) ∧ f (x a.1) = 0 :=
    ⟨e.comp (RestrictedProduct.evalRingHom _ v), ce.comp (RestrictedProduct.continuous_eval v), he,
      (congrArg e (hx a.1 v fun q => hw _ (fun m => (X.type _).1 m a.2.2) (q ▸ hv))).trans e.map_zero⟩
  have := (((cf.comp ((continuous_apply a.1).const_mul X.b.val)).tendsto x).comp (tendsto_comap (f := X.co))).const_sub (X.ι (star (a.2.1 (y a.1))))
  simpa [emb, z, show ∀ u : n → k, X.b.val * X.co u a.1 = algebraMap k _ (u a.1) from fun _ => X.b.mul_inv_cancel_left _, hf] using this

theorem IsPoly.padicAvatarAtRational_eq_eval {y P} (h : IsPoly L G (emb X.Φ y) P) (t : tors L = X.M n) : X.padicAvatarAtRational G y = MvPolynomial.eval₂Hom X.ι (pt X y) P := by
  have s := X.isLevel_std (n := n)
  obtain ⟨m, hm, sub⟩ := s.lat.exists_nsmul (s.tors.trans t.symm)
  have e (a) (ha : a ∈ stdLat X.Φ n) : G (emb X.Φ y + m • a) = (tr (star (emb X.Φ y)) P).eval (star (m • a)) := by rw [h _ (sub a ha), eval_tr, star_add, add_comm]
  have eps (R : MvPolynomial (n × X.Φ) ℂ → Prop) (Q) (a : R Q) (b : ∀ P, R P → P = Q) : Classical.epsilon R = Q := b _ (Classical.epsilon_spec ⟨Q, a⟩)
  rw [padicAvatarAtRational, eps _ (tr (star (emb X.Φ y)) P), ← MvPolynomial.coe_eval₂Hom, tr, MvPolynomial.eval₂Hom_bind₁]
  · congr 2; ext; simp [pt, sub_mul]
  · exact ⟨m, hm, e⟩
  · refine fun Q ⟨r, hr, q⟩ => poly_ext (z := 0) s.lat (mul_ne_zero hr hm) fun a ha => ?_
    rw [zero_add, mul_smul, ← q _ (nsmul_mem ha m), smul_comm, e _ (nsmul_mem ha r)]

structure IsNat (c : Chart X.ι L) (G : (n × X.Φ → ℂ) → ℂ) (F : (n → Af k) → ℂ_[p]) : Prop where
  poly : ∃ L, tors L = X.M n ∧ ∀ z ∈ c.gen, ∃ P, IsPoly L G z P
  tendsto : ∀ x ∈ X.tube c, Tendsto (X.padicAvatarAtRational G) (fl X x) (𝓝 (F x))
  limit : X.IsLimit (X.tube c) F

theorem IsNat.eq (h : IsNat c G F) (hx : x ∈ X.tube c) : X.padicAvatar₂ G x = F x := (h.tendsto x hx).limUnder_eq
theorem IsNat.self (h : IsNat c G F) : IsNat c G (X.padicAvatar₂ G) :=
  ⟨h.poly, fun x hx => h.eq hx ▸ h.tendsto x hx, limit_mono h.limit subset_rfl fun _ hx => (h.eq hx).symm⟩

theorem Reg.isNat (h : Reg X c.gen G) (hL : tors L = X.M n) : IsNat c G (ex X G) := by
  obtain ⟨L', t, r⟩ := id h
  have e (z) (hz : z ∈ c.gen) : IsPoly (L ⊓ L') G z (.C (G z)) := fun a ha => by simpa using r.periodic ha.2 hz ((c.isAff.add_mem_iff ha.1).2 hz)
  exact ⟨⟨_, tors_inf' hL t, fun z hz => ⟨_, e z hz⟩⟩, fun x hx => tendsto_const_nhds.congr' ((h.ev hL hx).mono fun y h => by
    simp [(e _ (c.tube_subset_gen h.1)).padicAvatarAtRational_eq_eval (tors_inf' hL t), h.2]), (h.alg_ex hL subset_rfl).limit⟩
theorem Reg.avatar_eq_of_mem_tube (h : Reg X c.gen G) (hL : tors L = X.M n) (hx : x ∈ X.tube c) : X.padicAvatar₂ G x = ex X G x := (h.isNat hL).eq hx

theorem IsNat.both (hL : tors L = X.M n) : IsNat c G F → IsNat c G' F' → IsNat c (G + G') (F + F') ∧ IsNat c (G * G') (F * F') := by
  rintro ⟨⟨L₁, t₁, h₁⟩, a, l⟩ ⟨⟨L₂, t₂, h₂⟩, b, m⟩
  choose! P hP using h₁
  choose! Q hQ using h₂
  have t := tors_inf' t₁ t₂
  have e (z) (hz : z ∈ c.gen) : IsPoly (L₁ ⊓ L₂) (G + G') z (P z + Q z) ∧ IsPoly (L₁ ⊓ L₂) (G * G') z (P z * Q z) := by
    constructor <;> intro a h <;> simp [hP z hz a h.1, hQ z hz a h.2]
  refine ⟨⟨⟨_, t, fun z h => ⟨_, (e z h).1⟩⟩, fun x hx => ((a x hx).add (b x hx)).congr' ?_, l.add m⟩,
    ⟨_, t, fun z h => ⟨_, (e z h).2⟩⟩, fun x hx => ((a x hx).mul (b x hx)).congr' ?_, l.mul m⟩
  all_goals
    filter_upwards [(ev_tube hL).1 hx] with y h
    replace h := c.tube_subset_gen h
    simp [(e _ h).1.padicAvatarAtRational_eq_eval t, (e _ h).2.padicAvatarAtRational_eq_eval t, (hP _ h).padicAvatarAtRational_eq_eval t₁, (hQ _ h).padicAvatarAtRational_eq_eval t₂]

theorem isNat_zeta (hL : tors L = X.M n) {L'} (t : tors L' = X.M n) (h : IsZeta L' c.gen G) : IsNat c G (X.padicAvatar₂ G) := by
  have := Classical.decEq n
  obtain ⟨H, o, θ, hθ, v, h⟩ := h
  have l := c.pol.lat.inf (hL.trans t.symm)
  have u := tors_inf' hL t
  obtain ⟨v', e : v' ᵥ* c.H = _⟩ := vecMul_surjective_iff_isUnit.2 c.pol.pos.isUnit (v ᵥ* H)
  have a := theta_anti (inf_le_right (a := L)) hθ
  have b := theta_anti (inf_le_left (b := L')) c.int.mem
  have r : Reg X c.gen fun z => G z - fderiv ℂ c.θ z v' / c.θ z := ⟨_, u, _, (o.mono l inf_le_right).add (c.pol.mono l inf_le_left),
    _, mul_mem_theta a b, _, wronskian a b e.symm, fun z hz => ⟨mul_ne_zero (h z hz).1 hz, by simp only [(h z hz).2]; exact div_sub_div _ _ (h z hz).1 hz⟩⟩
  have P (z) (hz : z ∈ c.gen) : IsPoly (L ⊓ L') G z (.C (G z) + ∑ a, .C (π * (v ᵥ* H) a) * (.X a - .C (star (z a)))) := fun a ha => by
    rw [(h _ ((c.isAff.add_mem_iff ha.1).2 hz)).2, deriv_period hθ ha.2, theta_add_period hθ ha.2, mul_div_mul_left _ _ (Complex.exp_ne_zero _),
      add_div, mul_div_cancel_right₀ _ (h z hz).1, (h z hz).2, herm, dotProduct_mulVec]
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  have key : ∀ ε > 0, ∃ f, Alg X (X.tube c) f ∧ ∀ x ∈ X.tube c, ∀ᶠ y in fl X x, ‖X.padicAvatarAtRational G y - f x‖ ≤ ε := fun ε hε => by
    obtain ⟨L₁, t₁, G₁, r₁, le⟩ := X.legendre hL c v' hε
    have r := (r.both ⟨L₁, t₁, r₁⟩).1
    refine ⟨_, r.alg_ex hL subset_rfl, fun x hx => (r.ev hL hx).mono fun y h => (congrArg norm ?_).trans_le (le _ h.1)⟩
    rw [h.2, (P _ (c.tube_subset_gen h.1)).padicAvatarAtRational_eq_eval u, e, map_add, map_sum, add_sub_right_comm]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun a _ => ?_) <;> simp [pt] <;> ring
  choose f a b using key
  have cv (x hx) := converges fun ε e => ⟨_, b ε e x hx⟩
  exact ⟨⟨_, u, fun z h => ⟨_, P z h⟩⟩, cv, limit_iff.2 fun ε e => ⟨_, a ε e, fun x hx => le_of_tendsto ((cv x hx).sub_const _).norm (b ε e x hx)⟩⟩

theorem isNat (hL : tors L = X.M n) (h : G ∈ natAlg (X.M n) c.gen) : IsNat c G (X.padicAvatar₂ G) := by
  induction h using Algebra.adjoin_induction with
  | mem G h => obtain ⟨L', t, h | h⟩ := h; exacts [(Reg.isNat ⟨L', t, h⟩ hL).self, isNat_zeta hL t h]
  | algebraMap a => exact ((Reg.const hL c a).isNat hL).self
  | add _ _ _ _ a b => exact (a.both hL b).1.self
  | mul _ _ _ _ a b => exact (a.both hL b).2.self
end TowerAvatar
open TowerAvatar

theorem exists_approx (hL : tors L = X.M n) (c : Chart X.ι L) (hF : F ∈ X.sec R (X.tube c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L', tors L' = X.M n ∧ ∃ G, IsReg L' c.gen G ∧ ∀ x ∈ X.core (X.tube c), ‖F x - X.padicAvatar₂ G x‖ ≤ ε := by
  obtain ⟨L', t, d, G, r, s, e⟩ := hF.1 ε hε
  replace s := subset_of_etale ⟨L, hL, c, rfl⟩ ⟨L', t, d, rfl⟩ fun x h => s ⟨h.1, fun i w m => h.2 i w m.1⟩
  obtain ⟨B, hB⟩ := (Reg.alg_ex ⟨L', t, r⟩ t s).limit.bounded
  have l := c.pol.lat.inf (hL.trans t.symm)
  have u := tors_inf' hL t
  obtain ⟨c', c1, c2⟩ := exists_down hL u l inf_le_left c
  obtain ⟨d', d1, d2⟩ := exists_down t u l inf_le_right d
  simp only [c1, c2, d1, d2] at r s e hB ⊢
  obtain ⟨G', a, b⟩ := approx u (r.mono l inf_le_right) s hB hε
  exact ⟨_, u, G', a, fun x h => by rw [Reg.avatar_eq_of_mem_tube ⟨_, u, a⟩ u h.1]; exact TowerAvatar.add_le (e x h) (b x h.1) _⟩

section
variable (hL : tors L = X.M n) (c : Chart X.ι L) {G G' : (n × X.Φ → ℂ) → ℂ} (hG : G ∈ natAlg (X.M n) c.gen)
include hL

theorem exists_hom_eq_avatar {x : n → Af k} (hx : x ∈ X.tube c) : ∃ e : natAlg (X.M n) c.gen →+* ℂ_[p],
    (∀ G, e G = X.padicAvatar₂ G.1 x) ∧ (∀ a, e (algebraMap ℂ _ a) = X.ι a) ∧ ∀ G, EqOn G.1 0 c.gen → e G = 0 := by
  have cst (a G) (e : EqOn G (fun _ => a) c.gen) : X.padicAvatar₂ G x = X.ι a := by
    have r : Reg X c.gen G := ⟨L, hL, (c.isAff.isReg_const a).congr e.symm⟩
    obtain ⟨y, a, b⟩ := (r.ev hL hx).exists
    rw [r.avatar_eq_of_mem_tube hL hx, b, e (c.tube_subset_gen a)]
  have b (G G' : natAlg (X.M n) c.gen) := (isNat hL G.2).both hL (isNat hL G'.2)
  exact ⟨⟨⟨⟨fun G => X.padicAvatar₂ G.1 x, (cst 1 _ fun _ _ => rfl).trans (map_one _)⟩, fun G G' => (b G G').2.eq hx⟩,
    (cst 0 _ fun _ _ => rfl).trans (map_zero _), fun G G' => (b G G').1.eq hx⟩, fun _ => rfl, fun a => cst a _ fun _ _ => rfl,
    fun G e => (cst 0 _ e).trans (map_zero _)⟩

theorem avatar_co_eq_of_isReg {L' : Submodule ℤ (n × X.Φ → ℂ)} (hL' : tors L' = X.M n) (h : IsReg L' c.gen G) {x : n → k}
    (hx : emb X.Φ x ∈ c.tube) : X.padicAvatar₂ G (X.co x) = X.ι (G (emb X.Φ x)) :=
  have m := (co_mem_tube hL c x).2 hx
  (Reg.avatar_eq_of_mem_tube ⟨L', hL', h⟩ hL m).trans (at_co (Reg.ev ⟨L', hL', h⟩ hL m)).2

include hG

theorem isLimit_tube_avatar : X.IsLimit (X.tube c) (X.padicAvatar₂ G) := (isNat hL hG).limit

theorem avatar_co_eq_padicAvatarAtRational {x : n → k} (hx : emb X.Φ x ∈ c.tube) : X.padicAvatar₂ G (X.co x) = X.padicAvatarAtRational G x :=
  tendsto_nhds_unique (((isNat hL hG).tendsto _ ((co_mem_tube hL c x).2 hx)).mono_left (tendsto_pure_nhds X.co x).le_comap) (tendsto_pure_nhds _ x)

theorem avatar_apply_zero (h0 : 0 ∈ c.tube) : X.padicAvatar₂ G 0 = X.ι (G 0) := by
  rw [← map_zero (emb X.Φ)] at h0
  obtain ⟨L', t, h⟩ := (isNat hL hG).poly
  obtain ⟨P, h⟩ := h _ (c.tube_subset_gen h0)
  rw [← map_zero X.co, avatar_co_eq_padicAvatarAtRational hL c hG h0, h.padicAvatarAtRational_eq_eval t, show pt X (0 : n → k) = 0 by ext; simp [pt]]
  simpa using congrArg X.ι (h 0 (zero_mem _)).symm

theorem avatar_mulVec_equivariant [DecidableEq n] (γ : GL n k) (h : ∀ z ∈ c.gen, G' ((X.gl γ).val *ᵥ z) = G z) {x : n → Af k}
    (hx : x ∈ X.tube c) : X.padicAvatar₂ G' (γ.val.map (algebraMap k _) *ᵥ x) = X.padicAvatar₂ G x := by
  have m := tendsto_mulVec_fl (X := X) γ⁻¹.val (γ.val.map (algebraMap k _) *ᵥ x)
  rw [mulVec_mulVec, ← Matrix.map_mul, γ.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at m
  refine ((((isNat hL hG).tendsto x hx).comp m).congr' ((m.eventually ((ev_tube hL).1 hx)).mono fun y hy => ?_)).limUnder_eq
  obtain ⟨L', t, hP⟩ := (isNat hL hG).poly
  obtain ⟨P, hP⟩ := hP _ (c.tube_subset_gen hy)
  obtain ⟨L₁, -, t₁, into⟩ := exists_into γ⁻¹.val (tors_inf' hL t)
  have : TowerAvatar.IsPoly L₁ G' (emb X.Φ y) (MvPolynomial.bind₁ (fun a => ∑ j, .C (star (a.2.1 (γ⁻¹.val a.1 j))) * .X (j, a.2)) P) := fun a ha => by
    have := (h _ ((c.isAff.add_mem_iff (into a ha).1).2 (c.tube_subset_gen hy))).trans (hP _ (into a ha).2)
    rw [← mat_emb, ← mulVec_add, mulVec_mulVec, show (X.gl γ).val * mat X γ⁻¹.val = 1 from (X.gl γ).mul_inv, one_mulVec] at this
    rw [this, eval_bind]; congr 2; ext; simp [mat_apply]
  rw [this.padicAvatarAtRational_eq_eval t₁, Function.comp_apply, hP.padicAvatarAtRational_eq_eval t, MvPolynomial.eval₂Hom_bind₁]
  congr 2; ext a
  simp [pt, emb, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

theorem exists_conv_eqOn_avatar_translate {w : Pl k} (hw : w ∈ X.mult) {I : Type} [Fintype I] (b : I → ℂ) (t : I → n → Af k)
    (ht : ∀ i, t i ∈ zeroAt {w}ᶜ)
    (h : ∀ N ∈ 𝓝 (0 : n → Af k), ∃ (a : I → n → k) (r : ℕ), (∀ i, emb X.Φ (a i) ∈ L ∧ X.co (a i) - t i ∈ N) ∧
      EqOn ((conv (A := ℂ) (∑ i, Finsupp.single (emb X.Φ (a i)) (b i)) ^ r) G) 0 c.gen)
    {x : n → Af k} (hx : x ∈ X.tube c) : ∑ i, X.ι (b i) * X.padicAvatar₂ G (x - t i) = 0 := by
  have pick {E : I → (n → k) → Prop} (e : ∀ i, ∀ᶠ a in fl X (t i), E i a) : ∃ (a : I → n → k) (r : ℕ), (∀ i, emb X.Φ (a i) ∈ L ∧ E i (a i)) ∧
      ∀ z ∈ c.gen, (fun G y => ∑ i, b i * G (y - emb X.Φ (a i)))^[r] G z = 0 := by
    obtain ⟨a, r, h1, h2⟩ := h _ (eventually_all.2 fun i => ((continuous_add_const (t i)).tendsto' 0 _ (zero_add _)).eventually (eventually_comap.1 (e i)))
    refine ⟨a, r, fun i => ⟨(h1 i).1, (h1 i).2 i _ (by simp)⟩, fun z hz => Eq.trans ?_ (h2 hz)⟩
    rw [Module.End.pow_apply, conv, ← Finsupp.linearCombination_apply]
    refine congrArg (fun f : (_ → ℂ) → _ => f^[r] G z) ?_
    ext; simp
  have mem {x} (hx : x ∈ X.tube c) (i) : x - t i ∈ X.tube c := by
    obtain ⟨a, _, h, -⟩ := pick fun i => cauchy hL (t i)
    rw [sub_eq_add_neg]
    exact add_tube hL hx ((tendsto_approxFilter_of_continuous continuous_neg (map_neg X.co) _).frequently ((h i).2.mono fun y m => by simpa using add_mem m (h i).1).frequently)
  have nat := isNat hL hG
  refine EqOn.of_subset_closure (g := 0) ?_ (continuousOn_finset_sum _ fun i _ => (continuousOn_const (c := X.ι (b i))).mul
    (nat.limit.continuousOn.comp (continuous_sub_right (t i)).continuousOn fun x hx => mem hx i)) continuousOn_const subset_closure subset_rfl hx
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨L', t', hq⟩ := nat.poly
  have gen (a : L) := c.tube_subset_gen (c.add_mem_tube hy a.2)
  choose q hq using fun a => hq _ (gen a)
  obtain ⟨a, r, h1, h2⟩ := pick fun i => cauchy t' (t i)
  have := congrArg (MvPolynomial.eval₂Hom X.ι (pt X y)) (semisimple c.pol.lat (c.pol.lat.inf (hL.trans t'.symm)) inf_le_left
    (hL.trans (tors_inf' hL t').symm) b (fun i => ⟨_, (h1 i).1⟩) (fun x a h => hq x a h.2) fun x hx => h2 _ (gen ⟨x, hx⟩))
  simp only [map_sum, map_zero, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval₂Hom_C] at this
  refine (Finset.sum_congr rfl fun i _ => congrArg (X.ι (b i) * ·) ?_).trans this
  refine tendsto_nhds_unique_of_eventuallyEq ((nat.tendsto _ (mem ((co_mem_tube hL c y).2 hy) i)).comp
    (tendsto_approxFilter_of_continuous (continuous_sub_left (X.co y)) (map_sub X.co y) (t i))) (tendsto_pt hw (ht i) y _) ((h1 i).2.mono fun u m => ((hq _).move ?_).padicAvatarAtRational_eq_eval t')
  convert neg_mem m using 1; simp; abel

end
end ArtinSoluble.Z.K.CMTypeData
