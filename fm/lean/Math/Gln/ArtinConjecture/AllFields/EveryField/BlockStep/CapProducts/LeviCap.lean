import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.LeviCocycle
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CapCommutation
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace MetaplecticCaps
open Ch _root_.ArtinAllFields.Cx Lc _root_.ArtinAllFields.Cx.Blk _root_.ArtinAllFields.Cx.End EndMap AffineBundleTrace Topology Matrix
variable {p n q g : ℕ} [Fact p.Prime] [NeZero q] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {k : GeneralLinearOver K (n + 1) → GA K (n + 1) → ZMod q}
open ArtinAllFields.Zeta (latOne IsBasis Chr Hyp)
open ArtinAllFields.Zeta.RankOneChains (Pic)
variable {r : ℕ} {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}

attribute [local irreducible] EndMap.em

abbrev LeviVertexPair₂ (n : ℕ) (K : Type) [Field K] := SubspaceFlagVertex K n × SubspaceFlagVertex K 1
def iv (v : LeviVertexPair₂ n K) : LeviBlockGroup n K := (v.1.g, v.2.g)⁻¹
def mv (γ : LeviBlockGroup n K) : LeviVertexPair₂ n K → LeviVertexPair₂ n K := Prod.map (γ.1 • ·) (γ.2 • ·)
theorem iv_mv_eq_mul_inv (γ) (v : LeviVertexPair₂ n K) : iv (mv γ v) = iv v * γ⁻¹ := _root_.mul_inv_rev γ (v.1.g, v.2.g)
theorem leviGauge_eq (v) : leviGauge k v = kL k (iv v) := funext fun _ => by rw [kL, iv, map_inv]; rfl

variable (X S k u τ) in
def nf (c : List (ZMod q) → R) (s : Finset (Fin (r + 1))) (t : List (LeviVertexPair₂ n K)) (m : LeviBlockGroup n (Af K)) : R :=
  c (t.map fun v => leviCocycleAtClass X S k ((iv v).1, 1) m) + ∑ a ∈ s, c (t.map fun v => ta S (τ a) (iv v).2.det) * (leviCocycleAtClass X S k (sc (u a)) m).val

variable (X S k) in
def Adm (g : ℕ) (w : List (LeviVertexPair₂ n K) → LeviBlockGroup n (Af K) → R) : Prop := ∀ t, Good p S k (w t) ∧ (t.length = g + 1 → ∀ γ m, w (t.map (mv γ)) m = w t (em X γ⁻¹ * m))

variable (X S k u τ) in
def HasNf (g : ℕ) (c : List (ZMod q) → R) (s : Finset (Fin (r + 1))) : Prop :=
  ∃ b, Adm X S k g b ∧ ∀ t m, t.length = g + 2 → c (List.map (leviGauge k · m) t) - nf X S k u τ c s t m = cob (b · m) t

variable {M : ℕ} {B : Sh.Blk (n + 1) M K} {ζ : K} (co : Sh.Meta.IsCocycle X S B ζ k) {G : Type} [Group G] {𝔅 : Set (GA K n × G × R)} (ab : Absorbs p S 𝔅 (stab k))
  {V : Rep.{0} R G} {c : List (ZMod q) → R}

section
variable (lev : IsLev p S) (ba : IsBasis S u 0 τ ψ)
include co ab lev ba

theorem adm_nf (cl : IsClass g c) (s) : Adm X S k g (nf X S k u τ c s) := fun t => by
  refine ⟨.op (· + ·) (.map (.list (fun _ => good_leviCocycleAtClass co ab _) t) c) (.sum (fun a => (good_leviCocycleAtClass co ab _).map fun x => _ * (x.val : R)) s), fun l γ m => ?_⟩
  have e (f : _ → ZMod q) (z) : c (t.map fun v => f v + z) = c (t.map f) := by rw [← cl.inv (t.map f) z (by simpa), List.map_map]; rfl
  simp only [nf, List.map_map, Function.comp_def, iv_mv_eq_mul_inv, Prod.fst_mul, Prod.snd_mul, kP_mul_fst_cocycle co, ta, map_mul, toAdd_mul, e, kP_em_mul_of_mem_unit co ab lev (Zeta.RankOneChains.sUnit_princ.1 (ba.unit _))]

theorem nf_one (z : (q : R) = 0) : HasNf X S k u τ 0 (cOne (R := R)) .univ := by
  obtain ⟨φ, g, e⟩ := exists_cob co ab lev ba
  obtain ⟨f, h⟩ : ∃ f : ZMod q →+* R, ∀ x, (x.val : R) = f x := ⟨ZMod.castHom (ringChar.dvd z) R, by simp⟩
  refine ⟨fun t m => f (φ (em X (iv t.headI) * m)), fun t => ⟨(g.left _).map f, fun l γ m => ?_⟩, fun t m l => ?_⟩
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 l
    simp only [List.map, List.headI, iv_mv_eq_mul_inv, map_mul, mul_assoc]
  obtain ⟨v, w, rfl⟩ := List.length_eq_two.1 l
  simp only [nf, List.map, cOne, cob, List.headI, h, leviGauge_eq, e, map_add, map_sub, map_sum, f.map_mul, sub_mul, Finset.sum_sub_distrib, mul_comm (leviCocycleAtClass ..)]
  ring

theorem nf_two : HasNf X S k u τ 1 (cTwo (R := R)) {0} := by
  obtain ⟨φ, g, e⟩ := exists_cob co ab lev ba
  choose L gL mul val using exists_int X k lev ba
  have un (a) := kP_em_mul_of_mem_unit co ab lev (Zeta.RankOneChains.sUnit_princ.1 (ba.unit a))
  obtain ⟨I, gI, mul, e⟩ : ∃ I : LeviBlockGroup n K → _ → ℤ, (∀ γ, Good p S k (I γ)) ∧ (∀ γ δ m, I (γ * δ) m = I γ (em X δ * m) + I δ m) ∧
      ∀ γ m, kL k γ m = leviCocycleAtClass X S k (γ.1, 1) m + leviCocycleAtClass X S k (sc (u 0)) m * ta S (τ 0) γ.2.det + I γ m := by
    refine ⟨_, fun γ => Good.op (· + ·) (.sum (fun a => .op (fun x y => (x.val * y : ℤ)) (good_leviCocycleAtClass co ab (sc (u a.succ))) (gL a γ)) .univ)
      (.op (fun x y => (x.val - y.val : ℤ)) (g.left (em X γ)) g), fun γ δ m => ?_, fun γ m => ?_⟩
    · simp only [un, mul, mul_add, Finset.sum_add_distrib, map_mul, mul_assoc]; ring
    · rw [e, Fin.sum_univ_succ]; simp [val]; ring
  let D (γ δ : LeviBlockGroup n K) (m) : ℤ := (kL k δ m - kL k γ m).val - (leviCocycleAtClass X S k (δ.1, 1) m - leviCocycleAtClass X S k (γ.1, 1) m).val -
    (ta S (τ 0) δ.2.det - ta S (τ 0) γ.2.det).val * (leviCocycleAtClass X S k (sc (u 0)) m).val - (I δ m - I γ m)
  have dv (γ δ m) : q * (D γ δ m / q) = D γ δ m := Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by
    simp only [D, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, e]; ring))
  have gD (γ δ) : Good p S k (D γ δ) := .op (· - ·) (.op (· - ·) (.op (· - ·) (.op (fun x y : ZMod q => ((x - y).val : ℤ)) (good_kL co _) (good_kL co _))
    (.op (fun x y : ZMod q => ((x - y).val : ℤ)) (good_leviCocycleAtClass co ab _) (good_leviCocycleAtClass co ab _))) ((good_leviCocycleAtClass co ab _).map fun x => _ * (x.val : ℤ))) (.op (· - ·) (gI δ) (gI γ))
  refine ⟨fun t m => (D (iv t.headI) (iv t.tail.headI) m / q : ℤ), fun t => ⟨(gD ..).map fun x => ((x / q : ℤ) : R), fun l γ m => ?_⟩, fun t m l => ?_⟩
  · obtain ⟨v, w, rfl⟩ := List.length_eq_two.1 l
    simp only [D, List.map, List.headI, List.tail, iv_mv_eq_mul_inv, Prod.fst_mul, Prod.snd_mul, kP_mul_fst_cocycle co, kL_mul co, mul, ta, map_mul, toAdd_mul, un, add_sub_add_right_eq_sub]
  obtain ⟨v, w, x, rfl⟩ := List.length_eq_three.1 l
  simp only [nf, List.map, cob, List.headI, List.tail, leviGauge_eq, Finset.sum_singleton, cast_cTwo (R := R), sub_zero, ← Int.cast_natCast (R := R), ← Int.cast_mul, ← Int.cast_add, ← Int.cast_sub]
  refine congrArg _ (mul_left_cancel₀ (NeZero.ne (q : ℤ)) ?_)
  simp only [mul_sub, mul_add, ← mul_assoc, carry, dv]
  simp only [D]; ring
end

theorem cob_smul {I Y : Type} (w : List I → Y → R) (f : Y → W) (t y) : cob (fun t y => w t y • f y) t y = cob (w · y) t • f y := by
  induction t generalizing w with
  | nil => simp
  | cons i t ih => simp [cob, sub_smul, ih fun l => w (i :: l)]

section
variable (ok : Zeta.RankOneChains.Ok p S (1 : (Af K)ˣ →* Rˣ))
include ab ok

theorem Good.mem {φ : _ → R} (h : Good p S k φ) {f} (m : f ∈ leviSpan X S (Sh.indSub 𝔅 V) 1) : (fun y => φ y • f y) ∈ leviSpan X S (Sh.indSub 𝔅 V) 1 := by
  have : Absorbs p S 𝔅 (stab k ⊓ (latOne p S).comap (.snd ..)) :=
    ⟨fun b m => ⟨ab.1 b m, by simp [pm]⟩, fun t => ⟨ab.2 t, by simp [pm, latOne, part_part]⟩, fun j m => ⟨ab.3 j m, part_mem_cong _ (part_mem_cong _ m.2)⟩⟩
  let _t : TopologicalSpace R := ⊥
  have _d : DiscreteTopology R := ⟨rfl⟩
  exact this.mult ok h.1.continuous (fun j m => h.2 j m.1 m.2) id f m

variable (X) in
include X in
theorem Good.low {φ : _ → R} (h : Good p S k φ) {f} (m : f ∈ coef S (cong p K n) (Sh.indSub 𝔅 V)) (ℓ) : (fun y => φ (y, ℓ) • f y) ∈ coef S (cong p K n) (Sh.indSub 𝔅 V) := by
  have le : leviSpan X S (Sh.indSub 𝔅 V) 1 ≤ (coef S (cong p K n) (Sh.indSub 𝔅 V)).comap (.funLeft R V (·, ℓ)) :=
    Submodule.span_le.2 (by rintro _ ⟨f, m, g, -, rfl⟩; exact Submodule.smul_mem (coef ..) (g ℓ) m)
  simpa [LinearMap.funLeft, Function.comp_def, Zeta.RankOneChains.delta] using le (h.mem ab ok (Submodule.subset_span ⟨f, m, _, Zeta.RankOneChains.LatticeCoefficients.delta_mem X ok ℓ, rfl⟩))

theorem Adm.isCap {w : _ → _ → R} (h : Adm X S k g w) : (X.leviSys S (Sh.indSub 𝔅 V) 1 ⟨∅, ∅⟩).IsCap (X.leviSys S (Sh.indSub 𝔅 V) 1 ⟨∅, ∅⟩) id id g fun t f y => w t y • f y where
  act _ _ := rfl
  lin t _ := .of_comb fun r a _ b _ => by ext; simp [smul_comm r]
  eqv γ t l f _ := funext fun y => by have := (h t).2 l γ y; rw [map_inv, EndMap.em] at this; exact congrArg (· • _) this
  null s _ _ _ _ _ m := by rw [List.map_id]; exact fun a l => smul_eq_zero_of_right _ (m a l)
  sub s t _ _ f m := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
    rw [List.map_id]
    exact Submodule.mem_sup.2 ⟨_, (h t).1.mem ab ok ha, fun y => w t y • b y, fun a l => smul_eq_zero_of_right _ (hb a l), funext fun _ => (smul_add ..).symm⟩

include co in
theorem isGauge_low (ℓ) : IsGauge (X.low S (Sh.indSub 𝔅 V) ⟨∅, ∅⟩) (X.low S (Sh.indSub 𝔅 V) ⟨∅, ∅⟩).act fun v a => kL k (v.g⁻¹, 1) (a, ℓ) where
  eqv γ a := ⟨1, (X.emb γ)⁻¹ * a, kL k (γ⁻¹, 1) (a, ℓ), fun _ => (one_smul ..).symm, fun v => by
    show kL k ((γ * v.g)⁻¹, 1) _ = _
    simpa [EndMap.em] using kL_mul co (v.g⁻¹, 1) (γ⁻¹, 1) (a, ℓ)⟩
  sub _ v u _ m := (((good_kL co (v.g⁻¹, 1)).map u).low X ab ok m ℓ :)
  null _ _ _ _ m a l := smul_eq_zero_of_right _ (m a l)
end

theorem isGauge_one (τ : Chr q K) : IsGauge (X.one S (1 : (Af K)ˣ →* Rˣ)) (X.one S (1 : (Af K)ˣ →* Rˣ)).act fun v _ => ta S τ v.g⁻¹.det :=
  ⟨fun γ a => ⟨1, (X.emb γ)⁻¹ * a, ta S τ γ⁻¹.det, fun _ => (one_smul ..).symm, fun v => by show ta S τ (γ * v.g)⁻¹.det = _; simp [ta]⟩,
    fun _ _ u _ m => Submodule.smul_mem _ (u _) m, fun _ _ u _ m => Submodule.smul_mem _ (u _) m⟩

variable (X S g c) in
def capOne (τ : Chr q K) : Module.End R (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch := Sys.cap _ _ id g (mulBy c fun v _ => ta S τ v.g⁻¹.det)

def con {A A' : Type} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] (l : A' →ₗ[R] R) : TensorProduct R A A' →ₗ[R] A := (TensorProduct.rid R _).toLinearMap ∘ₗ l.lTensor _

theorem con_leviAlexanderWhitney {π : Submodule R (GA K n → W)} {𝓘} (st : X.IsStep S π 1 𝓘) {l : _ →ₗ[R] R} {ℓ} (g) (w : _ → R) (h : ∀ s, l (Zeta.RankOneChains.gen X S 1 ℓ s) = if s.length = g + 1 then w s else 0)
    (s) {f} (m : f ∈ coef S (cong p K n) π) : con l (X.leviAlexanderWhitney₂ S π 1 𝓘 (Sys.of _ s fun a => Zeta.RankOneChains.delta (R := R) X S 1 ℓ a.2 • f a.1)) =
      w ((s.drop (s.length - (g + 1))).map Prod.snd) • Sys.of _ ((s.take (s.length - g)).map Prod.fst) f := by
  unfold Zeta.RankOneChains.gen at h
  rw [st.kunneth.2.1 s f m _ (Zeta.RankOneChains.LatticeCoefficients.delta_mem X st.1 ℓ), map_sum]
  simp only [con, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, h, List.length_map, List.length_drop]
  by_cases z : s.length - g = 0
  · rw [Finset.sum_eq_zero fun i _ => by rw [if_neg (by omega), zero_smul]]; simp [z]
  rw [Finset.sum_eq_single_of_mem (s.length - (g + 1)) (Finset.mem_range.2 (by omega)) fun i _ _ => by rw [if_neg (by omega), zero_smul], if_pos (by omega),
    show s.length - (g + 1) + 1 = s.length - g by omega]

theorem levi_ext {π : Submodule R (GA K n → W)} {𝓘} (st : X.IsStep S π 1 𝓘) {A : Type} [AddCommGroup A] [Module R A] {F F' : (X.leviSys S π 1 𝓘).Ch →ₗ[R] A}
    (h : ∀ s ℓ, ∀ f ∈ coef S (cong p K n) π, F (Sys.of _ s fun a => Zeta.RankOneChains.delta (R := R) X S 1 ℓ a.2 • f a.1) = F' (Sys.of _ s fun a => Zeta.RankOneChains.delta (R := R) X S 1 ℓ a.2 • f a.1)) : F = F' := by
  refine Sys.hom_ext fun s _ f m => ?_
  have lin := (X.leviSys S π 1 𝓘).isCo_of.lin s
  let P : Submodule R _ := ⟨⟨⟨{f | f ∈ (X.leviSys S π 1 𝓘).sub s ∧ F (Sys.of _ s f) = F' (Sys.of _ s f)},
    fun a b => ⟨add_mem a.1 b.1, by rw [lin.add _ a.1 _ b.1, map_add, map_add, a.2, b.2]⟩⟩, by simp⟩,
    fun r _ a => ⟨Submodule.smul_mem _ r a.1, by rw [lin.smul r _ a.1, map_smul, map_smul, a.2]⟩⟩
  suffices (X.leviSys S π 1 𝓘).sub s ≤ P from (this m).2
  refine sup_le (Submodule.span_le.2 ?_) fun f m => ⟨Submodule.mem_sup_right m, by rw [of_congr (Φ := X.leviSys S π 1 𝓘) (Submodule.mem_sup_right m) (zero_mem _) (by rw [sub_zero]; exact m)]; simp⟩
  rintro _ ⟨f, m, g, l, rfl⟩
  refine Zeta.RankOneChains.LatticeCoefficients.ps_ind X st.1 (P := fun g => End.box R W _ _ f g ∈ P) (fun r ℓ => ?_) (fun _ _ _ _ a b => by rw [map_add]; exact add_mem a b) g l
  rw [map_smul]
  exact P.smul_mem r ⟨Submodule.mem_sup_left (Submodule.subset_span ⟨f, m, _, Zeta.RankOneChains.LatticeCoefficients.delta_mem X st.1 ℓ, rfl⟩), h s ℓ f m⟩

include co ab in
theorem levi_cap [Fintype (Pic X S)] (st : X.IsStep S (Sh.indSub 𝔅 V) 1 ⟨∅, ∅⟩) (ba : IsBasis S u 0 τ ψ) (cl : IsClass (g + 1) c) {I} (h : HasNf X S k u τ g c I)
    (Ψ : _ → Module.End R (X.low S (Sh.indSub 𝔅 V) ⟨∅, ∅⟩).Ch)
    (hΨ : ∀ ℓ a s, ∀ f ∈ coef S (cong p K n) (Sh.indSub 𝔅 V), Ψ a (Sys.of _ s f) = Sys.of _ s fun y => ((kL k (sc (u a)) (y, ℓ)).val : R) • f y) :
    letI Φ := X.leviSys S (Sh.indSub 𝔅 V) 1 ⟨∅, ∅⟩
    ∃ (N : Pic X S → Module.End R _) (F : Module.End R Φ.Ch), (∀ i, IsHom (-(g + 1 : ℕ)) (N i)) ∧ Zeta.FrameConstruction.Sim R (Φ.cap Φ id (g + 1) (mulBy c (leviGauge k))) F ∧
      con (Zeta.mass R X S) ∘ₗ X.leviAlexanderWhitney₂ S _ 1 _ ∘ₗ F =
        (∑ i, N i ∘ₗ con (Zeta.RankOneChains.massAt R X S i) + ∑ a ∈ I, Ψ a ∘ₗ con (Zeta.mass R X S ∘ₗ capOne (g + 1) X S c (τ a))) ∘ₗ X.leviAlexanderWhitney₂ S _ 1 _ := by
  classical
  obtain ⟨b, ad, e⟩ := h
  have adm := adm_nf co ab st.lev ba cl I
  have cap := adm.isCap (V := V) ab st.1
  have low (i : Pic X S) := (isGauge_low (V := V) co ab st.1 i.out).isCocycle cl
  refine ⟨_, _, fun i => (low i).isHom X.valid_sys X.valid_sys, .of ((ad.isCap ab st.1).htpy ((isGauge_levi co ab st.1).isCap cl.1) cap valid_levi valid_levi fun s t _ l f _ y _ => ?_),
    levi_ext st fun s ℓ f m => ?_⟩
  · refine (Submodule.mem_bot R).2 ?_
    rw [Pi.sub_apply, Pi.sub_apply, cob_smul, ← e t y l, sub_smul]; exact sub_self _
  have dm := Zeta.RankOneChains.LatticeCoefficients.delta_mem X st.1 ℓ
  have sw (t) : (fun y => nf X S k u τ c I t y • Zeta.RankOneChains.delta (R := R) X S 1 ℓ y.2 • f y.1) = fun y => Zeta.RankOneChains.delta (R := R) X S 1 ℓ y.2 • nf X S k u τ c I t (y.1, ℓ) • f y.1 := funext fun y => by
    by_cases l : ℓ⁻¹ * y.2 ∈ latOne p S
    · rw [← (adm t).1.2 _ (ab.lat l) l (y.1, ℓ), smul_comm]; simp
    · simp [Zeta.RankOneChains.delta, l]
  have e₁ (i) := con_leviAlexanderWhitney st (l := Zeta.RankOneChains.massAt R X S i) (ℓ := ℓ) 0 (fun _ => if ↑ℓ = i then 1 else 0) (fun s => by rw [Zeta.RankOneChains.massAt_gen X st.1]; grind) s m
  have e₂ (a) := con_leviAlexanderWhitney st (l := Zeta.mass R X S ∘ₗ capOne (g + 1) X S c (τ a)) (ℓ := ℓ) (g + 1) (fun s => c (s.map fun v => ta S (τ a) v.g⁻¹.det)) (fun s => by
    refine (congrArg (Zeta.mass R X S) ((((isGauge_one (τ a)).isCap cl.1).cap_of X.valid_sys X.valid_sys dm).trans
      (((X.one S 1).isCo_of.lin _).smul (c (List.map (fun v : SubspaceFlagVertex K 1 => ta S (τ a) v.g⁻¹.det) _)) _ dm))).trans ?_
    rw [map_smul, ← Zeta.RankOneChains.gen, Zeta.RankOneChains.mass_gen X st.1]
    by_cases l : s.length = g + 1 + 1
    · simp [l]
    · rw [if_neg l, if_neg (by simp; omega), smul_zero]) s m
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, e₁, e₂, map_smul]
  rw [cap.cap_of valid_levi valid_levi (Submodule.mem_sup_left (Submodule.subset_span ⟨f, m, _, dm, rfl⟩)), sw,
    con_leviAlexanderWhitney st 0 (fun _ => 1) (Zeta.RankOneChains.mass_gen X st.1 ℓ) _ ((adm _).1.low X ab st.1 m ℓ)]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Nat.sub_zero, List.take_length, (low _).cap_of X.valid_sys X.valid_sys m,
    hΨ (ℓ : Pic X S).out _ _ f m, List.map_id, List.length_map, ← List.map_take, ← List.map_drop]
  generalize s.drop _ = t, List.map Prod.fst (s.take _) = s
  let o := ((X.low S (Sh.indSub 𝔅 V) ⟨∅, ∅⟩).isCo_of.lin s).lm
  have := o.map_add ⟨_, mulBy_mem ((isGauge_low co ab st.1 (ℓ : Pic X S).out).sub s) m c (t.map Prod.fst)⟩
    (∑ a ∈ I, c ((t.map Prod.snd).map fun v => ta S (τ a) v.g⁻¹.det) • ⟨_, ((good_kL co (sc (u a))).map fun x => (x.val : R)).low X ab st.1 m (ℓ : Pic X S).out⟩)
  simp only [map_sum, map_smul] at this
  refine .trans (congrArg (Sys.of _ s) (funext fun y => ?_)) this
  simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, nf, mulBy, add_smul, Finset.sum_smul, mul_smul, List.map_map]
  rfl

end MetaplecticCaps

end ArtinAllFields.EF.BlockStep₂
