import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.CriticalPoint
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FlippedFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TowerIdentities
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Tame
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryExistence
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.Basic

noncomputable section

namespace ArtinSoluble.Z

open Filter Topology ArtinSoluble.D
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Base p} {F : Flip B} {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {S T : Set (Place p)}

namespace ZetaCocycleBoundary

theorem pow_mem_F (L : D.TotallyRealLayer) {g} (hg : g ∈ D.F) : ∃ n, g ^ p ^ n ∈ L.F := by
  obtain ⟨M, h⟩ := L
  induction h with
  | refl => exact ⟨0, by simpa⟩
  | @tail M M' _ s ih =>
    obtain ⟨n, h⟩ := ih
    have : (M'.toSubgroup.subgroupOf M).Normal := ⟨fun x hx a => s.galois.conj_mem a a.2 x hx⟩
    have : (g ^ p ^ n) ^ M'.toSubgroup.relIndex M ∈ M' := (M'.toSubgroup.subgroupOf M).pow_index_mem ⟨_, h⟩
    exact ⟨n + 1, by rwa [s.degree, ← pow_mul] at this⟩

theorem F_real (L : D.TotallyRealLayer) (g) : g * complexConjugation p * g⁻¹ ∈ L.F := by
  obtain ⟨n, h⟩ := pow_mem_F L (D.F_real g)
  obtain ⟨m, e⟩ := D.p_odd.pow (n := n)
  rw [conj_pow, e, pow_succ, pow_mul, sq, complexConjugation_sq₂] at h
  simpa using h

theorem mul_mem_E {a b} : a * b ∈ D.E.E ↔ (a ∈ D.E.E ↔ b ∈ D.E.E) := Subgroup.mul_mem_iff_of_index_two D.E.index_eq

theorem g₀_not_mem : D.g₀ ∉ D.E.E := ArtinSoluble.D.Local.g₀_notMem_E D

theorem conj_mem_K {c g} (hc : c ∈ L.F) (hg : g ∈ L.K) : c * g * c⁻¹ ∈ L.K :=
  ⟨D.conj_mem_K (Local.F_le L hc) hg.1, L.F.mul_mem (L.F.mul_mem hc hg.2) (L.F.inv_mem hc)⟩

theorem coord_anti {l} (h : L.IsCoord S l) {c} (hc : c ∈ L.F) (n : c ∉ D.E.E) {w} (hw : w ∈ pPlaces p) {g g' : L.G}
    (hg : ↑g ∈ w.D) (e : (g' : 𝔾 p) = c * g * c⁻¹) : l g' = -l g := by
  have m : D.g₀ ∈ L.F := D.Ω_le _ L.reach D.g₀_mem
  rw [← h.anti g ⟨_, conj_mem_K m g.2⟩ rfl]
  exact h.inv (c * D.g₀⁻¹) ⟨L.F.mul_mem hc (L.F.inv_mem m), mul_mem_E.2 (by simp [n, g₀_not_mem])⟩ (D.g₀ • w) (by simpa) _ _
    (Place.conj_mem_D_smul.2 hg) (by simp [e, mul_assoc])

open Classical in
def tw (χ : L.G →* (Qp p)ˣ) : Twist L.K := if h : Continuous χ then ⟨χ, h⟩ else 1

theorem tw_apply {χ : L.G →* (Qp p)ˣ} (h : Continuous χ) (g) : tw χ g = χ g := by rw [tw, dif_pos h]; rfl

variable (𝒯 : Torus Y L) (ξ : P.Chars p (Fin 𝒯.k)) {η : L.G →* (Qp p)ˣ}

theorem twist_apply (g) : (𝒯.twist ξ g : Qp p) = zq (D.sqrtEps (Subgroup.inclusion L.le g)).val * (ξ (𝒯.π g)).val := rfl

theorem continuous_auxiliaryMap : Continuous (zq (p := p)) := (continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val

theorem cont_twist : Continuous (𝒯.twist ξ) := Continuous.of_coeHom_comp <|
  (continuous_auxiliaryMap.comp (D.sqrtEps_spec.2.2.comp (continuous_inclusion L.le))).mul
    (Units.continuous_val.comp (ξ.comp 𝒯.π).continuous)

theorem cont_real (h : L.IsReal η) : Continuous η :=
  (isLocallyConstant_of_ker ⟨⟨_, h.isOpen⟩, fun _ => MonoidHom.mem_ker.1⟩).continuous

theorem tw_twist (h : L.IsReal η) (g) : tw (𝒯.twist ξ * η) g = (𝒯.twist ξ * η) g :=
  tw_apply (χ := 𝒯.twist ξ * η) ((cont_twist 𝒯 ξ).mul (cont_real h)) g

theorem twist_eq_one {g : L.G} (e : eps p g = 1) (h : ∀ i, 𝒯.l i g = 0) : 𝒯.twist ξ g = 1 := Units.ext <| by
  rw [twist_apply, D.sqrtEps_eq_one (g := Subgroup.inclusion L.le g) e, show 𝒯.π g = 1 from funext h]; simp

theorem ev_locChar (h : L.IsReal η) (g) :
    ∀ᶠ s in 𝓝 1, ∃ x : L.G, ↑x = B.dec g s ∧ B.locChar (tw (𝒯.twist ξ * η)) g s = 𝒯.twist ξ x := by
  filter_upwards [((L.K.isOpen.isOpenMap_subtype_val _ h.isOpen).preimage (map_continuous (B.dec g))).mem_nhds (x := 1)
    ⟨(1 : L.G), one_mem η.ker, (map_one _).symm⟩]
  rintro s ⟨⟨x, m⟩, k, rfl : x = _⟩
  exact ⟨⟨_, m⟩, rfl, by rw [B.locChar_eq _ m, tw_twist 𝒯 ξ h]; exact mul_eq_left.2 k⟩

theorem wt_inner (h : L.IsReal η) (g) {c} (hc : ofAbsGaloisRat p c ∈ L.F ⊓ D.E.E) :
    B.wt (tw (𝒯.twist ξ * η)) (g * c) = B.wt (tw (𝒯.twist ξ * η)) g := by
  rw [B.wt_def, B.wt_def]
  refine P.wtHom_congr ?_
  filter_upwards [ev_locChar (B := B) 𝒯 ξ h g, ev_locChar (B := B) 𝒯 ξ h (g * c)] with s ⟨x, a, b⟩ ⟨y, a', b'⟩
  rw [B.dec_mul_left, ← a] at a'
  rw [b, b', twist_apply, twist_apply, show 𝒯.π y = 𝒯.π x from funext fun i =>
    (𝒯.coord i).inv _ (inv_mem hc) _ (B.place_mem g) x y (a ▸ B.dec_mem_D g s) (by simpa),
    (D.sqrtEps_eq_iff (h := Subgroup.inclusion L.le x)).2 (by simp [a'])]

theorem wt_conj (h : L.IsReal η) (g) : B.wt (tw (𝒯.twist ξ * η)) g + B.wt (tw (𝒯.twist ξ * η)) (Qb.conj * g) = 1 := by
  have w := fun g => (B.isChar_locChar (tw (𝒯.twist ξ * η)) g).hasWt (B.isOpen_locSub g _) 1
  refine (((w g).add (w _)).congr ?_).unique P.HasWt.eps
  filter_upwards [ev_locChar (B := B) 𝒯 ξ h g, ev_locChar (B := B) 𝒯 ξ h (Qb.conj * g)] with s ⟨x, a, b⟩ ⟨y, a', b'⟩
  rw [← mul_inv_cancel_left g (_ * g), B.dec_mul_left, ← a] at a'
  have n := P.Log.norm_char (⟨𝒯.twist ξ, cont_twist 𝒯 ξ⟩ : Twist L.K)
  change P.padicLogarithm (B.locChar _ _ s).val + P.padicLogarithm (B.locChar _ _ s).val = P.padicLogarithm (PadicHodge.epsL s).val
  rw [b, b']
  refine (P.padicLogarithm_mul₂ (x := (𝒯.twist ξ x).val) (y := (𝒯.twist ξ y).val) (n x) (n y)).symm.trans (congrArg _ ?_)
  rw [twist_apply, twist_apply, show 𝒯.π y = (𝒯.π x)⁻¹ from funext fun i =>
    coord_anti (𝒯.coord i) (inv_mem (F_real L (ofAbsGaloisRat p g)⁻¹)) (mt inv_mem_iff.1 (D.E.complex _)) (B.place_mem g)
      (a ▸ B.dec_mem_D g s) (by simp [a', complexConjugation, mul_assoc]),
    (D.sqrtEps_eq_iff (g := Subgroup.inclusion L.le y) (h := Subgroup.inclusion L.le x)).2 (by simp [a']),
    mul_mul_mul_comm, map_inv, Units.mul_inv, mul_one, ← map_mul, ← Units.val_mul, ← sq, D.sqrtEps_spec.1,
    Subgroup.coe_inclusion, a, B.eps_dec]
  rfl

theorem hom_lift {l} (h : l ∈ Homs L.K S) : ∃ f : Cl L.K.toSubgroup S →* Multiplicative ℤ_[p], ∀ g, f (toCl _ S g) = .ofAdd (l g) :=
  (Cl.exists_lift (S := S) (fun _ n => (not_forall.1 (mt (IsFiniteZpModule.eq_one (p := p)) n)).imp fun U k => ⟨k, IsFiniteZpModule.exists_pow_mem U⟩)
    (⟨.mk' (fun g => .ofAdd (l g)) h.1, h.2.1⟩ : L.G →ₜ* Multiplicative ℤ_[p])
    h.2.2).elim fun f e => ⟨f.toMonoidHom, e⟩

theorem hom_torsion {l} (h : l ∈ Homs L.K S) {g} (hg : IsOfFinOrder (toCl _ S g)) : l g = 0 := by
  obtain ⟨f, e⟩ := hom_lift h
  exact (e g).symm.trans (f.isOfFinOrder hg).eq_one'

theorem onTorus {f : L.G → Qp p} (c : Continuous f) (h : ∀ a b, (∀ l ∈ Homs L.K T, l a = l b) → f a = f b) : OnTorus T f :=
  ⟨c, fun g t ht => h _ _ fun l hl => by rw [hl.1, hom_torsion hl ht, add_zero]⟩

theorem onCl (F : Flip B) {f : L.G → Qp p} (h : L.OnTame S f) (le : S ⊆ T) : OnCl (T \ F.mix) f :=
  .of h.1 fun a b e => h.2 a b fun l hl => by
    obtain ⟨f, k⟩ := hom_lift (l := l) (S := T \ F.mix) ⟨hl.1.1, hl.1.2.1, fun w hw g hg => by
      by_cases m : w ∈ F.mix
      exacts [hl.2 w (F.mix_subset m) g (w.I_le_D hg), hl.1.2.2 w (fun k => hw ⟨le k, m⟩) g hg]⟩
    exact Multiplicative.ofAdd.injective (by rw [← k, e, k])

theorem onTame_of_fn {f} (h : f ∈ Fn (Tame L.K T)) : L.OnTame T f := by
  induction h using Algebra.adjoin_induction with
  | mem f h => obtain ⟨l, hl, rfl⟩ := h; exact ⟨continuous_auxiliaryMap.comp hl.1.2.1, fun a b e => congrArg zq (e l hl)⟩
  | algebraMap r => exact ⟨continuous_const, fun _ _ _ => rfl⟩
  | add f g _ _ x y => exact ⟨x.1.add y.1, fun a b e => by simp [x.2 a b e, y.2 a b e]⟩
  | mul f g _ _ x y => exact ⟨x.1.mul y.1, fun a b e => by simp [x.2 a b e, y.2 a b e]⟩

theorem isCoeff (F : Flip B) {f : L.G → ℤ_[p]} (h : L.OnTame T f) : Flipped.IsCoeff F T fun g => zq (f g) :=
  ⟨onTorus (continuous_auxiliaryMap.comp h.1) fun a b e => congrArg zq (h.2 a b fun l hl => e l hl.1),
    fun w hw g t ht => congrArg zq (h.2 _ _ fun l hl => by rw [hl.1.1, hl.2 w (F.mix_subset hw) t (w.I_le_D ht), add_zero]),
    fun g => ⟨f g, rfl⟩⟩

theorem onTorus_twist (h : L.IsCyc η) (le : 𝒯.S ⊆ T) : OnTorus T (tw (𝒯.twist ξ * η)) := ⟨map_continuous _, fun g t ht => by
  have k := 𝒯.modulus.level.pPlaces_subset.trans le
  have e : eps p t = 1 := G.Char.eps_torsion (D := D.toSetting) L.le <| by
    have := (Cl.map (le_refl L.K.toSubgroup) k).toMonoidHom.isOfFinOrder ht
    rwa [← cl_coe, ← System.map_cl k, cl_coe]
  rw [map_mul, tw_twist 𝒯 ξ h.toIsReal t, MonoidHom.mul_apply, h.cyc t e,
    twist_eq_one 𝒯 ξ e fun i => hom_torsion (Homs.mono le (𝒯.coord i).hom) ht]
  simp⟩

def ell (l : L.G → ℤ_[p]) : L.G →ₜ* Multiplicative ℚ_[p] := Classical.epsilon fun f => ∀ g, (f g).toAdd = l g

theorem ell_apply {l} (h : l ∈ Homs L.K S) : ∀ g, (ell l g).toAdd = l g :=
  Classical.epsilon_spec (p := fun f : L.G →ₜ* Multiplicative ℚ_[p] => ∀ g, (f g).toAdd = l g)
    ⟨⟨.mk' (fun g => .ofAdd (l g : ℚ_[p])) (by simp [h.1]), continuous_ofAdd.comp (continuous_subtype_val.comp h.2.1)⟩, fun _ => rfl⟩

theorem twist_mul (θ : P.Chars p (Fin 𝒯.k)) (g) : 𝒯.twist (θ * ξ) g = θ (𝒯.π g) * 𝒯.twist ξ g :=
  mul_left_comm (L.half zq g) (θ (𝒯.π g)) (ξ (𝒯.π g))

theorem theta_mul (𝒞 : Coeffs B) (h : L.IsReal η) (n) :
    𝒞.theta (ell (𝒯.l 𝒯.ell)) n * tw (𝒯.twist ξ * η) = tw (𝒯.twist (𝒯.θ 𝒞.bd.toRoots n * ξ) * η) := DFunLike.ext _ _ fun g => by
  change 𝒞.bd.e (.ofAdd ((ell (𝒯.l 𝒯.ell) g).toAdd / (p : ℚ_[p]) ^ n)) * tw (𝒯.twist ξ * η) g = _
  simp only [tw_twist 𝒯 _ h, MonoidHom.mul_apply, twist_mul, mul_assoc, ell_apply (𝒯.coord _).hom, mul_left_inj]
  change _ = 𝒞.bd.e (.ofAdd ((∑ i, (Pi.single 𝒯.ell 1 : _ → ℚ_[p]) i * (𝒯.l i g : ℚ_[p])) / (p : ℚ_[p]) ^ n))
  simp [Pi.single_apply]

theorem theta_mem {t} (h : ξ ∈ 𝒯.X t) (z : P.Roots p) (n) : 𝒯.θ z n * ξ ∈ 𝒯.X t := fun a ha s hs => by
  refine (P.wtHom_congr (.of_forall fun x => ?_)).trans (h a ha s hs)
  simp only [Function.comp, twist_mul, Units.val_mul]
  generalize L.loc a x = g
  rw [P.padicLogarithm_mul₂ (y := (𝒯.twist ξ g).val) (P.Log.norm_char _ _) (P.Log.norm_char (⟨𝒯.twist ξ, cont_twist 𝒯 ξ⟩ : Twist L.K) g),
    add_eq_right, P.padicLogarithm_eq_zero_iff (P.Log.norm_char _ _)]
  exact MonoidHom.isOfFinOrder (⟨⟨fun ξ : P.Chars p (Fin 𝒯.k) => (ξ (𝒯.π g)).val, rfl⟩, fun _ _ => rfl⟩) (z.isOfFinOrder_θ _ n)

end ZetaCocycleBoundary

namespace Flip

variable (F)

theorem v_eq : F.v = B.inducedPlace F.τ₀ := by simpa [B.placesOf_eq] using F.v_mem

theorem exists_fr : ∃ s, F.v.IsFrob (B.loc F.τ₀ s)⁻¹ := by
  obtain ⟨φ, h⟩ := F.v.exists_isFrob
  exact ((B.mem_D_inducedPlace F.τ₀).1 (F.v_eq ▸ inv_mem h.mem_D)).imp fun s e => by rwa [e, inv_inv]

def fr : PadicHodge.Γ p := F.exists_fr.choose

def tau (n : ℕ) : GQ := F.τ₀ * B.loc F.τ₀ (F.fr ^ n)

theorem fr_pow {f : ℕ} (hf : f ≠ 0) {x : Qp p} (h : x ^ p ^ f = x) (n : ℕ) : (F.fr ^ n) x = x ^ p ^ n := by
  have hp : p.Prime := Fact.out
  suffices F.fr x = x ^ p by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, this, map_pow, ih, ← pow_mul]; rfl
  rcases eq_or_ne x 0 with rfl | h0
  · simp [hp.ne_zero]
  obtain ⟨m, e⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero f hp.ne_zero)
  have nd : ¬ p ∣ m := fun d => hp.not_dvd_one ((Nat.dvd_add_right d).1 (e ▸ dvd_pow_self p hf))
  have : NeZero m := ⟨by rintro rfl; simp at nd⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective (B.emb F.τ₀).injective).eq_pow_of_pow_eq_one (ξ := x)
    ((mul_eq_right₀ h0).1 (by rwa [e, pow_succ] at h))
  have c : F.v.char = p := by simp [F.v_eq]
  have : B.loc F.τ₀ F.fr ζ = ζ ^ F.v.char := F.exists_fr.choose_spec.inv_apply_root (n := m) 
    (by rwa [c, Nat.coprime_comm, hp.coprime_iff_not_dvd]) hζ.pow_eq_one
  rw [map_pow, ← B.emb_loc, this, c, map_pow, pow_right_comm]

theorem induces_tau (n) : F.Induces (F.tau n) := by
  rw [Induces, B.placesOf_eq, v_eq]
  exact ⟨1, one_mem _, F.tau n, rfl, ((B.inducedPlace_eq_iff F.τ₀ _).2 ⟨_, rfl⟩).trans (one_smul _ _).symm⟩

variable (D) in
structure Fits : Prop where
  E : ∀ g, g ∈ D.E.E ↔ toAbsoluteGalois p g ∈ B.E
  k : ∀ g, g ∈ D.𝔨 ↔ toAbsoluteGalois p g ∈ F.k
  loc : ∃ a ∈ F.k, D.w = B.place (F.τ₀ * a) ∧ D.loc = B.dec (F.τ₀ * a)

open Classical in
def wtD (τ : GQ) (k : ℤ) (g : GQ) : ℤ := if g ∈ F.embeddingsOver₂ τ then -k else 1 + k

namespace Fits

open ZetaCocycleBoundary

variable {F} (h : F.Fits D)
include h

theorem ofType (n : ℕ) : F.OfType n (F.tau (n : ZMod D.f).val) := by
  obtain ⟨a, ha, -, e⟩ := h.loc
  have := (D.loc_mem (F.fr ^ D.f)).2 fun x hx => by
    rw [F.fr_pow (by have := D.three_le; omega) hx, hx]; simp
  rw [h.k, e, B.toAbsoluteGalois_decomposition_eq_local, B.loc_mul_left, mul_mem_cancel_right ha, mul_mem_cancel_left (inv_mem ha)] at this
  refine ⟨(B.loc F.τ₀ F.fr)⁻¹, F.exists_fr.choose_spec, ?_⟩
  change _ ∈ F.k
  convert pow_mem this (n / D.f)
  simp only [tau, ← B.locHom_apply, map_pow, inv_inv, inv_mul_eq_iff_eq_mul, mul_assoc, ← pow_mul, ← pow_add, ZMod.val_natCast,
    Nat.mod_add_div]

theorem wt_eq {t k} {χ : L.G →* (Qp p)ˣ} (c : Continuous χ) (w : L.HasWt t k χ) {g} (hg : g ∈ F.embeddingsOver₂ (F.tau t.val)) :
    B.wt (tw χ) g = -k := by
  obtain ⟨a, ha, -, e⟩ := h.loc
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ F.k, g = F.tau t.val * b := ⟨_, hg, by simp⟩
  rw [← w (ofAbsGaloisRat p (b⁻¹ * a)) ((h.k _).2 (by simpa using mul_mem (inv_mem hb) ha)) (1 * F.fr ^ t.val)
    fun x hx => F.fr_pow (by have := D.three_le; omega) hx _, B.wt_def, P.wt, P.wt, ← P.wtHom_conj]
  refine P.wtHom_congr ((B.ev_dec_mem L.K (F.tau t.val * b)).mono fun s hs => ?_)
  have : ofAbsGaloisRat p (b⁻¹ * a) * D.loc ((F.fr ^ t.val)⁻¹ * s * F.fr ^ t.val) * (ofAbsGaloisRat p (b⁻¹ * a))⁻¹ = B.dec (F.tau t.val * b) s := by
    rw [e, B.dec_mul_left, B.dec_mul_left, tau, B.dec_mul_loc]; simp [mul_assoc]
  rw [B.locChar_eq _ hs, tw_apply c, Function.comp, Fields.TotallyRealLayer.loc, this, show Lines.inK L.K.toSubgroup _ = ⟨_, hs⟩ from dif_pos hs]

variable (𝒯 : Torus Y L)

theorem inComp {k : GQ → Finset ℤ} {t} (hk : ∀ g, ∀ i ∈ k g, |i| ≤ Y.vert.k t) {ξ} (hξ : ξ ∈ 𝒯.X t) {η} (hη : L.IsReal η)
    (hT : 𝒯.S ∪ L.ram η ⊆ T) : F.InComp k (F.tau t.val) T (F.wtD (F.tau t.val) (Y.vert.k t)) (tw (𝒯.twist ξ * η)) := by
  have w : ∀ g ∈ F.embeddingsOver₂ (F.tau t.val), B.wt (tw (𝒯.twist ξ * η)) g = -Y.vert.k t := fun g hg => by
    rw [← h.wt_eq (cont_twist 𝒯 ξ) hξ hg, B.wt_def, B.wt_def]
    refine P.wtHom_congr ((ev_locChar (B := B) 𝒯 ξ hη g).mono ?_)
    rintro s ⟨⟨x, m⟩, rfl : x = _, e⟩
    rw [e, B.locChar_eq _ m, tw_apply (cont_twist 𝒯 ξ)]
  refine ⟨F.induces_tau _, fun v hv g hg => ?_, fun g hg => ?_, fun g hg => ?_, ?_⟩
  · have n : v ∉ 𝒯.S := fun m => hv (hT (.inl m))
    rw [tw_twist 𝒯 ξ hη, MonoidHom.mul_apply, twist_eq_one 𝒯 ξ (Place.eps_eq_one_of_mem_I
      (fun m => n (𝒯.modulus.level.pPlaces_subset m)) hg) fun i => (𝒯.coord i).hom.2.2 v n g hg, one_mul]
    exact of_not_not fun ne => hv (hT (.inr ⟨g, hg, ne⟩))
  · rw [wtD, if_pos hg]
    exact ⟨by simp [w g hg], fun i hi => by have := abs_le.1 (hk g i hi); omega⟩
  · have m : Qb.conj⁻¹ * g ∈ F.embeddingsOver₂ (F.tau t.val) := by simpa [embeddingsOver₂, mul_assoc] using hg
    have e := wt_conj (B := B) 𝒯 ξ hη (Qb.conj⁻¹ * g)
    rw [w _ m, mul_inv_cancel_left] at e
    rw [wtD, if_neg]
    · exact ⟨by push_cast; linear_combination e, fun i hi => by have := abs_le.1 (hk g i hi); omega⟩
    intro m'
    have i : ∀ x y, x * y ∈ B.E ↔ (x ∈ B.E ↔ y ∈ B.E) := fun _ _ => Subgroup.mul_mem_iff_of_index_two B.index
    simpa [i, B.imaginary] using ((i _ _).1 (F.le_E m)).symm.trans ((i _ _).1 (F.le_E m'))
  · obtain ⟨M, e⟩ := exists_of_fixed (L := L.F ⊓ D.E.E) fun g e => ⟨Local.F_fixed L g e, D.K_le_E (D.K_fixed g e)⟩
    have e' : ∀ g, g ∈ M ↔ ofAbsGaloisRat p g ∈ L.F ⊓ D.E.E := fun g => by rw [← e, toAbsGaloisRat_ofAbsGaloisRat]
    refine ⟨M, 1, fun g hg => ?_, fun g hg => (e g).2 ⟨hg.2, D.K_le_E hg.1⟩, fun g => ?_,
      fun g _ => ⟨fun c hc => wt_inner 𝒯 ξ hη g ((e' c).1 hc), wt_conj 𝒯 ξ hη g⟩⟩
    · simpa using (h.k _).1 (D.le_𝔨 ⟨Local.F_le L ((e' g).1 hg).1, ((e' g).1 hg).2⟩)
    · simp only [e', map_mul, map_inv]
      exact ⟨L.F.mul_mem (inv_mem (by simpa [complexConjugation] using F_real L 1)) (F_real L _),
        mul_mem_E.2 (iff_of_false (mt inv_mem_iff.1 (by simpa [complexConjugation] using D.E.complex 1)) (D.E.complex _))⟩

theorem smul_place_mem {x g} (e : x ∈ D.E.E ↔ g ∈ B.E) : x • B.place g ∈ D.E.P := by
  obtain ⟨a, ha, w, -⟩ := h.loc
  have m : F.τ₀ * a ∈ B.E := mul_mem F.τ₀_mem (F.le_E ha)
  rw [← mul_inv_cancel_left (F.τ₀ * a) g, B.place_mul, ← w, smul_smul]
  refine (D.E.v.isPrimeSet_prime _).stable _ (?_ : _ ∈ D.E.E) _ D.w_mem
  rw [mul_mem_E, e, inv_mem_iff, h.E,
    toAbsGaloisRat_ofAbsGaloisRat, mul_mem_cancel_left (inv_mem m)]

theorem isEll (le : 𝒯.S ⊆ T) : F.IsEll T (ell (𝒯.l 𝒯.ell)) := by
  have c := 𝒯.coord 𝒯.ell
  refine ⟨fun w hw g hg => Multiplicative.toAdd.injective ?_, fun v _ g hg => ?_⟩
  · rw [ell_apply c.hom, c.hom.2.2 w (mt (@le w) hw) g hg]; rfl
  simp only [ell_apply c.hom, Base.P, B.placesOf_eq]
  constructor <;> rintro ⟨a, ha, rfl⟩
  · exact 𝒯.ell_eq (B.place a) (by simpa using h.smul_place_mem (x := 1) (g := a) (by simp [ha.2 rfl])) g (Place.I_le_D _ hg)
  · have := 𝒯.ell_eq _ (h.smul_place_mem (g := a) (iff_of_false g₀_not_mem (by simpa [Base.type] using ha)))
      ⟨_, conj_mem_K (D.Ω_le _ L.reach D.g₀_mem) g.2⟩ (Place.conj_mem_D_smul.2 (Place.I_le_D _ hg))
    rw [c.anti g _ rfl] at this
    simpa [neg_eq_iff_eq_neg] using this

end Fits

end Flip

end ArtinSoluble.Z
