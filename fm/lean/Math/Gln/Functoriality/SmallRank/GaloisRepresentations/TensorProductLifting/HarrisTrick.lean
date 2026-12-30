import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Transfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.TameCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1
variable {l m m' k : ℕ} [Fact l.Prime]

lemma iso_tensorRep_of_iso {A : Type} [CommRing A] {H : Subgroup G} {r r₂ : Rep m A} {w w₂ : Rep m' A} (h : Iso H r r₂) (h' : Iso H w w₂) :
    Iso H (tn r w) (tn r₂ w₂) := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := h'
  have hZ : (tn (fun _ => X) (fun _ => Y) 1)⁻¹ = tn (fun _ => X⁻¹) (fun _ => Y⁻¹) 1 := by
    rw [inv_eq_iff_mul_eq_one, mt1.tensor_mul_tensor]
    simp only [inv_mul_cancel, mul_inv_cancel]
    exact mt1.tensor_eq_one_of_eq_one₂ _ _ _ rfl rfl
  refine ⟨tn (fun _ => X) (fun _ => Y) 1, fun g hg => ?_⟩
  rw [hZ]
  have e1 : tn (fun _ => X) (fun _ => Y) 1 = tn (fun _ => X) (fun _ => Y) g := rfl
  have e2 : tn (fun _ => X⁻¹) (fun _ => Y⁻¹) 1 = tn (fun _ => X⁻¹) (fun _ => Y⁻¹) g := rfl
  rw [e1, e2, mt1.tensor_mul_tensor, mt1.tensor_mul_tensor]
  exact mt1.tensor_rep_congr (hX g hg) (hY g hg)

lemma iso_reduction_tensorRep {H : Subgroup G} {r r₂ : Rep m (Ol l)} {w w₂ : Rep m' (Ol l)} (h : Iso H (red r) (red r₂))
    (h' : Iso H (red w) (red w₂)) : Iso H (red (tn r w)) (red (tn r₂ w₂)) := by
  rw [funext (mt1.red_tensor r w), funext (mt1.red_tensor r₂ w₂)]
  exact iso_tensorRep_of_iso h h'

lemma not_unram {ι : Ql l ≃+* ℂ} {L : Fld} {P : Ideal Zb} {n e q : ℕ} {R : Rep n (Ol l)} {ϑ : G → ℂˣ} (n0 : 0 < n)
    (i : InT ι L P R (charPowerOrbit n q ϑ)) (t : Tm L P e ϑ) (e1 : 1 < e) : ¬ Unram L P R := fun u => by
  obtain ⟨x, Y, a, b⟩ := i
  obtain ⟨-, -, -, g, hg, o⟩ := t
  have : (fun g => ((ϑ g ^ q ^ 0 : ℂˣ) : ℂ)) ∈ Finset.univ.val.map x := by
    rw [a, charPowerOrbit]
    exact Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 n0, rfl⟩
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
  have e2 := congrFun (hj) g
  have e3 := b g hg
  have g1 : gen R g = 1 := mt1.gen_one (u g hg)
  rw [g1] at e3
  have e4 := congrFun (congrFun e3 j) j
  simp only [Units.val_one, mul_one, Units.mul_inv, Matrix.map_one, map_zero, map_one, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at e4
  have e5 : ϑ g = 1 := Units.ext (by simpa using e2.symm.trans e4.symm)
  rw [e5, orderOf_one] at o
  omega

lemma imageBigOrPrimeToEll_of_iso {K : Fld} {r r₂ : Rep m (kl l)} (e : Iso (Gal K) r r₂) (h : ImageBigOrPrimeToEll K r) : ImageBigOrPrimeToEll K r₂ := by
  obtain ⟨X, hX⟩ := e
  rcases h with h | ⟨U, f, d, hU⟩
  · left
    have := (TameTaylorWilesSystems.adBasic m l _).2.2 X |>.2 h
    convert this using 1
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, ⟨g, hg, rfl⟩, (hX g hg.1).symm⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, hX g hg.1⟩
  · right
    have E := U.equivMapOfInjective (MulAut.conj X).toMonoidHom (MulAut.conj X).injective
    refine ⟨U.map (MulAut.conj X).toMonoidHom, Finite.of_equiv U E.toEquiv, ?_, fun g hg => ?_⟩
    · rw [← Nat.card_congr E.toEquiv]; exact d
    · exact ⟨r g, hU g hg, by simp [hX g hg, MulAut.conj_apply]⟩

lemma big_image_of_iso {K : Fld} {H : Subgroup G} {r r₂ : Rep m (kl l)} (e : Iso (Gal K) r r₂) (hH : H ≤ Gal K)
    (h : TameTaylorWilesSystems.IsBigSimpleModCentre (r '' H)) : TameTaylorWilesSystems.IsBigSimpleModCentre (r₂ '' H) := by
  obtain ⟨X, hX⟩ := e
  have := (TameTaylorWilesSystems.adBasic m l _).2.2 X |>.2 h
  convert this using 1
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, (hX g (hH hg)).symm⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g, hg, hX g (hH hg)⟩

lemma tameType_mul {K : Fld} {P : Ideal Zb} {e e' : ℕ} {ϑ ϑ' : G → ℂˣ} (h : Tm K P e ϑ) (h' : Tm K P e' ϑ')
    (cp : e.Coprime e') : Tm K P (e * e') (ϑ * ϑ') := by
  obtain ⟨a, ⟨N, fN, b⟩, c, g, hg, o⟩ := h
  obtain ⟨a', ⟨N', fN', b'⟩, c', g', hg', o'⟩ := h'
  have h1 : ϑ 1 = 1 := by simpa using a 1 (one_mem _) 1 (one_mem _)
  have h1' : ϑ' 1 = 1 := by simpa using a' 1 (one_mem _) 1 (one_mem _)
  have x1 : g ^ e' ∈ Ine P ⊓ Gal K := pow_mem hg _
  have x2 : g' ^ e ∈ Ine P ⊓ Gal K := pow_mem hg' _
  refine ⟨fun x hx y hy => ?_, ⟨N ⊔ N', fd_sup fN fN', fun x hx hN => ?_⟩, fun x hx => ?_, g ^ e' * g' ^ e,
    mul_mem x1 x2, ?_⟩
  · simp only [Pi.mul_apply, a x hx y hy, a' x hx y hy]
    exact mul_mul_mul_comm _ _ _ _
  · simp only [Pi.mul_apply, b x hx (Gal_sup_le_left hN), b' x hx (Gal_sup_le_right hN), mul_one]
  · simp only [Pi.mul_apply, mul_pow, pow_mul, c x hx, one_pow, one_mul]
    rw [← pow_mul, mul_comm, pow_mul, c' x hx, one_pow]
  · simp only [Pi.mul_apply, a _ x1 _ x2, a' _ x1 _ x2, hom_pow a hg h1, hom_pow a hg' h1, hom_pow a' hg h1', hom_pow a' hg' h1',
      c _ hg', c' _ hg, mul_one, one_mul]
    have e1 : orderOf (ϑ g ^ e') = e := by
      rw [Nat.Coprime.orderOf_pow (by rw [o]; exact cp), o]
    have e2 : orderOf (ϑ' g' ^ e) = e' := by
      rw [Nat.Coprime.orderOf_pow (by rw [o']; exact cp.symm), o']
    rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [e1, e2]; exact cp), e1, e2]

lemma order_mul {q e e' a b : ℕ} (cp : e.Coprime e') (cb : a.Coprime b) (ha : orderOf (q : ZMod e) = a)
    (hb : orderOf (q : ZMod e') = b) : orderOf (q : ZMod (e * e')) = a * b := by
  have tr : ∀ t, (q : ZMod (e * e')) ^ t = 1 ↔ (q : ZMod e) ^ t = 1 ∧ (q : ZMod e') ^ t = 1 := fun t => by
    have c : ∀ n : ℕ, (q : ZMod n) ^ t = 1 ↔ q ^ t ≡ 1 [MOD n] := fun n => by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rfl
    rw [c, c, c, Nat.modEq_and_modEq_iff_modEq_mul cp]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((tr _).2 ⟨?_, ?_⟩)) ?_
  · rw [pow_mul, ← ha, pow_orderOf_eq_one, one_pow]
  · rw [mul_comm, pow_mul, ← hb, pow_orderOf_eq_one, one_pow]
  · obtain ⟨x, y⟩ := (tr _).1 (pow_orderOf_eq_one (q : ZMod (e * e')))
    exact cb.mul_dvd_of_dvd_of_dvd (ha ▸ orderOf_dvd_of_pow_eq_one x) (hb ▸ orderOf_dvd_of_pow_eq_one y)

lemma sumM_sumM_swap {R : Type} [AddCommMonoid R] (a b c d : Multiset R) :
    multisetSumset (multisetSumset a d) (multisetSumset b c) = multisetSumset (multisetSumset b d) (multisetSumset a c) := by
  calc multisetSumset (multisetSumset a d) (multisetSumset b c) = multisetSumset a (multisetSumset d (multisetSumset b c)) := ke.multisetSumset_assoc _ _ _
    _ = multisetSumset a (multisetSumset (multisetSumset b d) c) := by rw [← ke.multisetSumset_assoc d, ke.multisetSumset_comm₃ d b]
    _ = multisetSumset a (multisetSumset c (multisetSumset b d)) := by rw [ke.multisetSumset_comm₃ _ c]
    _ = multisetSumset (multisetSumset a c) (multisetSumset b d) := (ke.multisetSumset_assoc _ _ _).symm
    _ = _ := ke.multisetSumset_comm₃ _ _

lemma tile_u {ua ub : ℕ} (hu : (ua = 1 ∧ ub = m * k) ∨ (ua = m * k ∧ ub = 1)) :
    multisetSumset (multisetSumset (apM m ub) (apM m' (m ^ 2 * k))) (multisetSumset (apM m ua) (apM k m)) = apM (m * m' * (m ^ 1 * k)) 1 := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact tile_all m m' k
  · rw [sumM_sumM_swap]; exact tile_all m m' k

theorem htU (hHtw : M.Htw) {u : ℕ} (pm : PrimeRankParameters m m' k) (hu : u = 1 ∨ u = m * k) {K : Fld} [NumberField K]
    {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin m)} {r : Rep m (Ol l)} {D : Set (Ideal Zb)} (dg : IsDivisionPlaceSet l m K D)
    (kD : ∀ P ∈ D, (k : Zb) ∉ P) (fm : IsTypedIwahoriForm π u l D ∅) (att : IsAttachedIntegerExponent π ι (hf m) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r))
    (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (hi : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K)
    (i0 : ImageBigOrPrimeToEll K (red r)) (ir : Irr (Gal K ⊓ Gal (cyc l)) (red r))
    (bg : l ∣ 2 * (m * k) → TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' (Gal K ⊓ Gal (cyc l) : Subgroup G))) :
    PadicHodge.D.cris m l K P r ∧ PadicHodge.D.dR m l K P r (hodgeTateArithProgression l m u) := by
  have lp : l.Prime := Fact.out
  rcases hu with rfl | rfl
  · have e : m ^ 0 * 1 = 1 := by simp
    have h := hHtw l m m 1 0 K ι π r D pm.pm pm.pm pm.m2 le_rfl (.inl rfl) odd_one pm.pm.one_lt.ne pm.pm.one_lt.ne
      (by norm_num) (by simp) (fun z => by simp at z; exact absurd z lp.one_lt.ne') dg
      (fun Q hQ z => (dg.1.max Q hQ).ne_top (Ideal.eq_top_of_isUnit_mem _ z (by simp)))
      (by rw [e]; exact fm) att ss P hP hl
    rw [e] at h
    exact ⟨h.1.1, h.2 hi i0 ir fun z => bg (by simp at z; exact absurd z lp.one_lt.ne')⟩
  · have e : m ^ 1 * k = m * k := by simp
    have h := hHtw l m m k 1 K ι π r D pm.pm pm.pm pm.m2 le_rfl (.inr pm.pk) (pm.pk.odd_of_ne_two pm.k2) pm.km pm.km
      (by norm_num) (by simp) (fun _ => rfl) dg kD (by rw [e]; exact fm) att ss P hP hl
    rw [e] at h
    exact ⟨h.1.1, h.2 hi i0 ir fun z => bg (z.mul_left 2)⟩

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1
variable {l m m' k : ℕ} [Fact l.Prime]

lemma div_two (hShp : H.TensorShapeAtDivisionPlaces) {n c e' e₁ e₂ : ℕ} {L M Mt L₂ : Fld} [NumberField M] {σ : Fin c → G} {ι : Ql l ≃+* ℂ}
    {w w' : Fin c → ℤ} {D : Set (Ideal Zb)} {θ θ' : G → (Ol l)ˣ} {W W' : Rep c (Ol l)} {χ χ' : Cusp M (Fin 1)}
    {ρ ρ' : Rep n (Ol l)} {P : Ideal Zb} {ϑ₁ ϑ₂ : G → ℂˣ} (har : HarrisFields c L M Mt L₂ σ)
    (fil : Fil L M Mt L₂ σ ι e' w D θ W χ) (fil' : Fil L M Mt L₂ σ ι e' w' D θ' W' χ') (dv : IsSplitPlaceSetAwayFromEll l L D) (hP : P ∈ D)
    (r : IsRep (loc L P) ρ) (r' : IsRep (loc L P) ρ') (n1 : ¬ l ∣ e₁) (n2 : ¬ l ∣ e₂)
    (a1 : Tm L P e₁ ϑ₁) (a2 : Tm Mt P e₁ ϑ₁) (a3 : e₁.Coprime (GaloisComparison.qq L P)) (a4 : orderOf (GaloisComparison.qq L P : ZMod e₁) = n)
    (a5 : orderOf (GaloisComparison.qq Mt P : ZMod e₁) = n) (a6 : InT ι L P ρ (charPowerOrbit n (GaloisComparison.qq L P) ϑ₁))
    (b1 : Tm L P e₂ ϑ₂) (b2 : Tm Mt P e₂ ϑ₂) (b3 : e₂.Coprime (GaloisComparison.qq L P)) (b4 : orderOf (GaloisComparison.qq L P : ZMod e₂) = n)
    (b5 : orderOf (GaloisComparison.qq Mt P : ZMod e₂) = n) (b6 : InT ι L P ρ' (charPowerOrbit n (GaloisComparison.qq L P) ϑ₂)) :
    DivAt False L P (tn ρ W) (tn ρ' W') ∧ Irr (loc Mt P) (gen ρ) ∧ Irr (loc L P) (gen (tn ρ W)) := by
  have lp : l.Prime := Fact.out
  obtain ⟨i1, i2, k₁, s₁, e₁', -, p, hp, pP, x⟩ := hShp l n c e₁ L M Mt L₂ σ ι e' w D θ W χ ρ P ϑ₁ har fil dv hP r n1 a1 a2 a3 a4 a5 a6
  obtain ⟨-, -, k₂, s₂, e₂', -, p', hp', pP', x'⟩ := hShp l n c e₂ L M Mt L₂ σ ι e' w' D θ' W' χ' ρ' P ϑ₂ har fil' dv hP r' n2 b1 b2 b3 b4 b5 b6
  have np : ∀ {q : ℕ}, q.Prime → (q : Zb) ∈ P → ¬ l ∣ q := fun hq pq z => by
    rw [Nat.prime_dvd_prime_iff_eq lp hq] at z
    subst z
    exact dv.ne _ hP pq
  refine ⟨⟨k₂, s₂, False.elim, e₁ * p * (e₂ * p'), ?_, fun g hg => ?_⟩, TensorProductLifting.irr_gen i1, TensorProductLifting.irr_gen i2⟩
  · rw [lp.dvd_mul, lp.dvd_mul, lp.dvd_mul]
    rintro ((z | z) | (z | z))
    exacts [n1 z, np hp pP z, n2 z, np hp' pP' z]
  · have hg' : g ∈ Ine P ⊓ Gal k₁ := by rw [← e₁', e₂']; exact hg
    exact ⟨by rw [pow_mul, x g hg', one_pow], by rw [mul_comm (e₁ * p), pow_mul, x' g hg, one_pow]⟩

theorem hs_L (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility) (hSim : K.Sim)
    (hLg : K.WeakTensorLocalConsequences) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hUn : H.Uninducing) (hL1 : L1r) (hPbc : M.Pbc)
    (hPde : M.Pde) {ua ub e' : ℕ} {K L M Mt L₂ : Fld} [NumberField K] [NumberField L] [NumberField M]
    {ι : Ql l ≃+* ℂ} {πa πb : Cusp K (Fin m)} {π' : Cusp K (Fin m')} {ra rb : Rep m (Ol l)} {r' : Rep m' (Ol l)}
    {D : Set (Ideal Zb)} {σ : Fin (m ^ 1 * k) → G} {θt θf : G → (Ol l)ˣ} {Wt Wf : Rep (m ^ 1 * k) (Ol l)}
    {χt χf : Cusp M (Fin 1)} {T₁ : Finset (Ideal Zb)} (pm : PrimeRankParameters m m' k)
    (hu : (ua = 1 ∧ ub = m * k) ∨ (ua = m * k ∧ ub = 1)) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅)
    (fa : IsTypedIwahoriForm πa ua l D ∅) (fb : IsTypedIwahoriForm πb ub l D ∅) (f' : IsTypedIwahoriForm π' (m ^ 2 * k) l D ∅)
    (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (ab : IsAttachedIntegerExponent πb ι (hf m) rb) (a' : IsAttachedIntegerExponent π' ι (hf m') r')
    (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)) (sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb)) (s' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r'))
    (ei : Iso (Gal K) (red ra) (red rb)) (pt : PT πb π')
    (crb : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P rb)
    (hE : (m - 1) / 2 + (m' - 1) / 2 + e' = (m * m' * (m ^ 1 * k) - 1) / 2)
    (tL : FieldTower₃ K L) (har : HarrisFields _ L M Mt L₂ σ) (lD : ∀ P ∈ D, loc K P ≤ Gal L)
    (hθ : ∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal Mt, θt g = θf g)
    (rich : ∃ P ∈ D, ∃ g ∈ Gal (kp K), ¬ Same (kp L) P (g • P))
    (hD : ∀ P ∈ D, GaloisComparison.qq Mt P = GaloisComparison.qq K P ^ k ∧ (Ine P ⊓ Gal Mt).relIndex (Ine P ⊓ Gal K) = m)
    (hred : ∀ g ∈ Gal L, red Wf g = red Wt g)
    (filT : Fil L M Mt L₂ σ ι e' (centredTensorWeight m k ub e') D θt Wt χt) (imT : ImW L (red Wt))
    (filF : Fil L M Mt L₂ σ ι e' (centredTensorWeight m k ua e') D θf Wf χf) (imF : ImW L (red Wf))
    (r₁ : GreenbergWilesCohomology.Reps (kp L) T₁) (t₁ : ∀ P ∈ T₁, (l : Zb) ∈ P)
    (c₁ : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P)
    (sim : ∀ Q ∈ T₁, PadicHodge.D.cris m' l L Q r' →
      simB PadicHodge.D (m * m' * (m ^ 1 * k)) l L Q (tn (tn ra r') Wt) (tn (tn rb r') Wf))
    (hiL : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ L) (imb : ImageBigOrPrimeToEll L (red rb)) (im' : ImageBigOrPrimeToEll L (red r'))
    (irL : Irr (Gal L ⊓ Gal (cyc l)) (red (tn rb r'))) (irM : Irr (Gal Mt ⊓ Gal (cyc l)) (red (tn rb r')))
    (bgb : l ∣ m ^ 1 * k → TameTaylorWilesSystems.IsBigSimpleModCentre (red rb '' (Gal L ⊓ Gal (cyc l) : Subgroup G)))
    (bg' : l ∣ m ^ 1 * k → TameTaylorWilesSystems.IsBigSimpleModCentre (red r' '' (Gal L ⊓ Gal (cyc l) : Subgroup G))) : PT πa π' := by
  have lp : l.Prime := Fact.out
  have inDefiniteUnitaryRange₂ := fa.rg
  have rgb := fb.rg
  have rg' := f'.rg
  have fdK := inDefiniteUnitaryRange₂.fd
  have fL := har.fdL
  have fLd : FiniteDimensional ℚ L := inferInstance
  have leL := le_of_fieldTower₃ tL
  have leML : Gal Mt ≤ Gal L := har.cap ▸ inf_le_left.trans (Gal_anti har.le)
  have om := inDefiniteUnitaryRange₂.odd
  have om' := rg'.odd
  have m0 : 0 < m := pm.pm.pos
  have m'0 : 0 < m' := pm.pm'.pos
  have cm : m.Coprime m' := (Nat.coprime_primes pm.pm pm.pm').2 pm.lt.ne
  have hUa := inDefiniteUnitaryRange₂.conjSelfDual₂.1
  have hUb := rgb.conjSelfDual₂.1
  have hU' := rg'.conjSelfDual₂.1
  have dvL : IsSplitPlaceSetAwayFromEll l L D := mt1.isSplitPlaceSetAwayFromEll_of_le fdK fL leL dv
  have sca : ∀ P ∈ D, IsSupercuspidalAt₂ πa P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := fa.ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo m0 fdK hUa t
  have scb : ∀ P ∈ D, IsSupercuspidalAt₂ πb P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := fb.ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo m0 fdK hUb t
  have sc' : ∀ P ∈ D, IsSupercuspidalAt₂ π' P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := f'.ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo m'0 fdK hU' t
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨πaL, uaL, bca⟩ := hBc m K L πa P₀ m0 fdK tL hUa (sca _ h0) (lD _ h0)
  obtain ⟨πbL, ubL, bcb⟩ := hBc m K L πb P₀ m0 fdK tL hUb (scb _ h0) (lD _ h0)
  obtain ⟨π'L, u'L, bc'⟩ := hBc m' K L π' P₀ m'0 fdK tL hU' (sc' _ h0) (lD _ h0)
  obtain ⟨-, -, -, -, -, uAa, uPa⟩ := hUp m K L πa πaL fdK tL hUa uaL bca
  obtain ⟨-, -, -, -, -, uAb, uPb⟩ := hUp m K L πb πbL fdK tL hUb ubL bcb
  obtain ⟨-, -, -, -, -, uA', uP'⟩ := hUp m' K L π' π'L fdK tL hU' u'L bc'
  have aaL : IsAttachedIntegerExponent πaL ι (hf m) ra := ((hAt l m K ι πa (hf m) ra m0 hUa aa).1 L πaL leL).1 bca
  have abL : IsAttachedIntegerExponent πbL ι (hf m) rb := ((hAt l m K ι πb (hf m) rb m0 hUb ab).1 L πbL leL).1 bcb
  have a'L : IsAttachedIntegerExponent π'L ι (hf m') r' := ((hAt l m' K ι π' (hf m') r' m'0 hU' a').1 L π'L leL).1 bc'
  have hqL : ∀ Q ∈ D, GaloisComparison.qq Mt Q = GaloisComparison.qq L Q ^ k := fun Q h => by
    rw [(hD Q h).1, residueCard_eq_of_split₂ leL (dv.max Q h) (lD Q h)]
  have iD : ∀ Q ∈ D, (Ine Q ⊓ Gal Mt).relIndex (Ine Q ⊓ Gal L) = m := fun Q h => by
    rw [inertia_inf_gal_eq_of_decomposition_le leL (lD Q h)]; exact (hD Q h).2
  have leI : ∀ Q, Ine Q ⊓ Gal Mt ≤ Ine Q ⊓ Gal L := fun Q => inf_le_inf_left _ leML
  have ck : k.Coprime m := (Nat.coprime_primes pm.pk pm.pm).2 pm.km
  have ck' : k.Coprime m' := (Nat.coprime_primes pm.pk pm.pm').2 pm.km'
  have bJ : m ≤ PrimeOrderBound m := mt1.le_primeOrderBound m
  have bJ' : m ≤ PrimeOrderBound m' := pm.lt.le.trans (mt1.le_primeOrderBound m')
  have tA := fun Q (h : Q ∈ D) => mt1.inertialType_orbit_over_both_fields hUp hGt (ι := ι) (Mt := Mt) (c' := k) inDefiniteUnitaryRange₂ tL uaL bca aa sa dv two sca h
    (fa.ty Q h) (lD Q h) ck m0 (hqL Q h) (leI Q) (by rw [iD Q h]; exact m0.ne') (by rw [iD Q h]; exact bJ)
  have tB := fun Q (h : Q ∈ D) => mt1.inertialType_orbit_over_both_fields hUp hGt (ι := ι) (Mt := Mt) (c' := k) rgb tL ubL bcb ab sb dv two scb h
    (fb.ty Q h) (lD Q h) ck m0 (hqL Q h) (leI Q) (by rw [iD Q h]; exact m0.ne') (by rw [iD Q h]; exact bJ)
  have tR := fun Q (h : Q ∈ D) => mt1.inertialType_orbit_over_both_fields hUp hGt (ι := ι) (Mt := Mt) (c' := k) rg' tL u'L bc' a' s' dv two sc' h
    (f'.ty Q h) (lD Q h) ck' m'0 (hqL Q h) (leI Q) (by rw [iD Q h]; exact m0.ne') (by rw [iD Q h]; exact bJ')
  have cma : Cmp πa ι ra := (hG l m K ι πa P₀ inDefiniteUnitaryRange₂ (dv.spl _ h0) (sca _ h0) (dv.ne _ h0)).1 ra aa sa
  have cmb : Cmp πb ι rb := (hG l m K ι πb P₀ rgb (dv.spl _ h0) (scb _ h0) (dv.ne _ h0)).1 rb ab sb
  have cmr : Cmp π' ι r' := (hG l m' K ι π' P₀ rg' (dv.spl _ h0) (sc' _ h0) (dv.ne _ h0)).1 r' a' s'
  have oth : ∀ {n : ℕ} {π : Cusp K (Fin n)}, (∀ P ∈ D, IsSupercuspidalAt₂ π P) → ∀ Q : Ideal Zb, Q.IsMaximal → HasOtherSupercuspidalPlace l π Q := fun sc Q hQ => by
    obtain ⟨P', h', -, fr⟩ := two_far two hQ
    exact ⟨P', dv.spl _ h', sc _ h', dv.ne _ h', fr⟩
  have noSa : ∀ Q ∈ D, ¬ Sph πaL Q := fun Q h z => by
    have zK := ((uPa Q).2.2.2.2.2.2.2.2 (lD Q h)).1 z
    have un := (((cma.2 Q (dv.max Q h) (oth sca Q (dv.max Q h))).1 (dv.ne Q h)).1 zK).1
    obtain ⟨e, ϑ, pe, -, -, ity, -, -, -, inL, -⟩ := tA Q h
    exact not_unram m0 inL ity.1 pe.one_lt fun g hg => un g ⟨hg.1, Gal_anti leL hg.2⟩
  have noSb : ∀ Q ∈ D, ¬ Sph πbL Q := fun Q h z => by
    have zK := ((uPb Q).2.2.2.2.2.2.2.2 (lD Q h)).1 z
    have un := (((cmb.2 Q (dv.max Q h) (oth scb Q (dv.max Q h))).1 (dv.ne Q h)).1 zK).1
    obtain ⟨e, ϑ, pe, -, -, ity, -, -, -, inL, -⟩ := tB Q h
    exact not_unram m0 inL ity.1 pe.one_lt fun g hg => un g ⟨hg.1, Gal_anti leL hg.2⟩
  obtain ⟨A₁, pta, sphA⟩ := (hPbc l m m' K L ι πb π' πbL π'L (hf m) (hf m') rb r' fdK tL hUb hU' ubL u'L bcb bc'
    ab a' (TensorProductLifting.irr_gen (irL.mono inf_le_left))).2 pt fun P z z' => by
      by_cases h : P ∈ D
      · exact absurd z (noSb P h)
      · obtain ⟨hPm, -⟩ := z
        exact .inl ⟨fb.sph P hPm h (by simp), f'.sph P hPm h (by simp)⟩
  obtain ⟨e, he⟩ : ∃ e, e = (m - 1) / 2 + (m' - 1) / 2 := ⟨_, rfl⟩
  have e1 : (e : ℤ) = hf m + hf m' := by rw [he]; exact Nat.cast_add _ _
  have a₁ : IsAttachedIntegerExponent A₁ ι e (tn rb r') := by
    rw [e1]
    exact ((hAt l m L ι πbL (hf m) rb m0 ubL abL).2.1 m' π'L (hf m') r' A₁ m'0 a'L).1 pta.2.1
  have hm2 : 2 * ((m - 1) / 2) = m - 1 := by
    obtain ⟨t, ht⟩ := om
    omega
  have hm2' : 2 * ((m' - 1) / 2) = m' - 1 := by
    obtain ⟨t, ht⟩ := om'
    omega
  have polT : ∀ {x : Rep m (Ol l)}, Pol (kp K) K (eps l) (gen x) → IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen (tn x r')) := fun p => by
    have := mt1.polarisation_tensor₂ (polarisedExponent_of_le fdK.1 fL.1 leL p hm2) (polarisedExponent_of_le fdK.1 fL.1 leL cmr.1 hm2')
    rwa [← mul_add, ← he] at this
  have hE' : (e + e' : ℤ) = hf (m * m' * (m ^ 1 * k)) := by
    rw [he]; exact_mod_cast hE
  have ok : Odd k := pm.pk.odd_of_ne_two pm.k2
  have tileB : ∀ φ, multisetSumset (A₁.inf φ) (Finset.univ.val.map fun j => (((e' : ℤ) - centredTensorWeight m k ua e' j : ℤ) : ℂ)) =
      apM (m * m' * (m ^ 1 * k)) 1 := fun φ => by
    rw [pta.2.2 φ, (uAb _).1 fb.ap φ, (uA' _).1 f'.ap φ, wf_tile om ok]
    exact tile_u hu
  have cp' : k.Coprime (m * m') := ck.mul_right ck'
  have tyK : ∀ Q ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ IsDepthZeroSupercuspidalType A₁ Q e₀ ϑ ∧ Tm Mt Q e₀ ϑ ∧
      orderOf (GaloisComparison.qq Mt Q : ZMod e₀) = m * m' ∧ InT ι L Q (tn rb r') (charPowerOrbit (m * m') (GaloisComparison.qq L Q) ϑ) := fun Q h => by
    obtain ⟨e₁, ϑ₁, p₁, j₁, l₁, y₁, -, -, -, i₁, -⟩ := tB Q h
    obtain ⟨e₂, ϑ₂, p₂, j₂, l₂, y₂, -, -, -, i₂, -⟩ := tR Q h
    exact ⟨_, _, mt1.inertialType_tensor_orbit hLg (K' := L) fL ubL u'L pta.1.1 pta.2.1 cm m0 m'0 pm.lt.ne p₁ p₂ l₁ l₂ y₁ y₂ i₁ i₂ cp'
      (hqL Q h) (leI Q) (by rw [iD Q h]; exact m0.ne') (by rw [iD Q h]; omega) (by rw [iD Q h]; omega)⟩
  have on : Odd (m * m') := om.mul om'
  have n1 : 1 < m * m' := by nlinarith [pm.pm.two_le, pm.pm'.two_le]
  obtain ⟨B', w0, rgB, aB, cB, lB, box, -, kn⟩ := core1 (e := e) hInd hLo hG hShp har filF on n1 dvL two pta.1 a₁
    (polT cmb.1) hE' tileB (fun Q h h' => sphA Q ((uPb Q).2.1 (fb.sph Q h h' (by simp)))
      ((uP' Q).2.1 (f'.sph Q h h' (by simp)))) ell tyK
  have m2' : m' ≠ 2 := fun z => by have := pm.pm.two_le; have := pm.lt; omega
  have big : Big L (red (tn (tn rb r') Wf)) := by
    obtain ⟨eb, ϑb, pb, jb, lb, yb, tmb, odb, cpb, inb, inMb⟩ := tB P₀ h0
    obtain ⟨er, ϑr, pr, jr, lr, yr, tmr, odr, cpr, inr, inMr⟩ := tR P₀ h0
    have mP := dv.max _ h0
    have nP := dv.ne _ h0
    exact ((hAdq l m _ L M Mt L₂ σ ι e' _ D θf Wf χf rb P₀ eb pm.pm pm.m2 hiL fLd (ab.1.mono (Gal_anti leL))
      ⟨pb, jb, lb, mP, nP, ϑb, yb.1, yb.2.1, yb.2.2.1, inb⟩ imb).2 har filF imF dvL h0
      ⟨pb, jb, lb, mP, nP, ϑb, tmb, cpb, odb, inMb⟩ bgb).2 m' er r' pm.pm' m2' pm.lt.ne (a'.1.mono (Gal_anti leL))
      ⟨pr, jr, lr, mP, nP, ϑr, yr.1, yr.2.1, yr.2.2.1, inr⟩ ⟨pr, jr, lr, mP, nP, ϑr, tmr, cpr, odr, inMr⟩ im' bg' irM
  have crr : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → PadicHodge.D.cris m' l L Q r' := fun Q hQ hl => by
    have t : LocalLiftingRing.At l L Q := ⟨fLd, hQ, hl⟩
    have tK : LocalLiftingRing.At l K Q := ⟨inferInstance, hQ, hl⟩
    have rbQ : IsRep (loc L Q) rb := ab.1.mono (loc_le.trans (Gal_anti leL))
    have r'Q : IsRep (loc L Q) r' := a'.1.mono (loc_le.trans (Gal_anti leL))
    obtain ⟨-, cW, -⟩ := filF.ell Q hQ hl
    have c1 := ((hSim l (m * m') _ L Q _ _ t (mt1.isRep_tensor₂ rbQ r'Q) (filF.rep.mono loc_le)).2.2.1 (box Q hQ hl).1).1
      har.odd.pos cW
    have cb := (BreuilKisin.deformationRing_hypotheses_holds.L.res m l K L Q rb rb tK t (loc_mono leL) (ab.1.mono loc_le) rbQ (.refl _ _)).1 (crb Q hQ hl)
    exact ((hSim l m m' L Q _ _ t rbQ r'Q).2.2.1 c1).2 m0 cb
  have tyT : ∀ Q ∈ D, ∃ (e₀ : ℕ) (ϑ : G → ℂˣ), ¬ l ∣ e₀ ∧ Tm L Q e₀ ϑ ∧ Tm Mt Q e₀ ϑ ∧ e₀.Coprime (GaloisComparison.qq L Q) ∧
      orderOf (GaloisComparison.qq L Q : ZMod e₀) = m * m' ∧ orderOf (GaloisComparison.qq Mt Q : ZMod e₀) = m * m' ∧
      InT ι L Q (tn ra r') (charPowerOrbit (m * m') (GaloisComparison.qq L Q) ϑ) := fun Q h => by
    obtain ⟨e₁, ϑ₁, p₁, j₁, l₁, y₁, -, -, -, i₁, -⟩ := tA Q h
    obtain ⟨e₂, ϑ₂, p₂, j₂, l₂, y₂, -, -, -, i₂, -⟩ := tR Q h
    have ne : e₁ ≠ e₂ := fun z => by
      subst z
      exact pm.lt.ne (y₁.2.2.1.symm.trans y₂.2.2.1)
    have cpe : e₁.Coprime e₂ := (Nat.coprime_primes p₁ p₂).2 ne
    have tmL := tameType_mul y₁.1 y₂.1 cpe
    have odL := order_mul cpe cm y₁.2.2.1 y₂.2.2.1
    refine ⟨e₁ * e₂, ϑ₁ * ϑ₂, ?_, tmL, mt1.tm_mul_of_relIndex_lt tmL p₁ p₂ (leI Q) (by rw [iD Q h]; exact m0.ne') (by rw [iD Q h]; omega)
      (by rw [iD Q h]; omega), Nat.Coprime.mul_left y₁.2.1 y₂.2.1, odL, ?_,
      mt1.inertialType_of_rel (mt1.inertialType_tensor i₁ i₂) (mt1.orb_rel y₁.1.2.2.1 y₂.1.2.2.1 y₁.2.2.1 y₂.2.2.1 cm m0 m'0)⟩
    · rw [lp.dvd_mul]
      rintro (z | z)
      · exact l₁ ((Nat.prime_dvd_prime_iff_eq lp p₁).1 z).symm
      · exact l₂ ((Nat.prime_dvd_prime_iff_eq lp p₂).1 z).symm
    · rw [hqL Q h]
      push_cast
      rw [Nat.Coprime.orderOf_pow (by rw [odL]; exact cp'.symm), odL]
  have rρ : IsRep (Gal L) (tn ra r') := mt1.isRep_tensor₂ (aa.1.mono (Gal_anti leL)) (a'.1.mono (Gal_anti leL))
  have rρ' : IsRep (Gal L) (tn rb r') := mt1.isRep_tensor₂ (ab.1.mono (Gal_anti leL)) (a'.1.mono (Gal_anti leL))
  have div : ∀ Q ∈ D, DivAt False L Q (tn (tn ra r') Wt) (tn (tn rb r') Wf) ∧ Irr (loc Mt Q) (gen (tn ra r')) ∧
      Irr (loc L Q) (gen (tn (tn ra r') Wt)) := fun Q h => by
    obtain ⟨e₁, ϑ₁, n₁, i₁, t₁, o₁, j₁⟩ := tyK Q h
    obtain ⟨e₂, ϑ₂, n₂, a₂, b₂, c₂, d₂, f₂, g₂⟩ := tyT Q h
    exact div_two hShp har filT filF dvL h (rρ.mono loc_le) (rρ'.mono loc_le) n₂ n₁ a₂ b₂ c₂ d₂ f₂ g₂ i₁.1 t₁ i₁.2.1
      i₁.2.2.1 o₁ j₁
  have polρ := polT cma.1
  have polR : Pol (kp L) L (eps l) (gen (tn (tn ra r') Wt)) := by
    have := mt1.polarisation_tensor₂ polρ filT.pol
    have h3 : 2 * e + 2 * e' = m * m' * (m ^ 1 * k) - 1 := by
      obtain ⟨t, ht⟩ := on.mul har.odd
      rw [he]
      omega
    rwa [h3] at this
  have unrR : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram L P (tn (tn ra r') Wt) := fun P hP h hl g hg => by
    have gK : g ∈ Ine P ⊓ Gal K := ⟨hg.1, Gal_anti leL hg.2⟩
    have u1 := (((cma.2 P hP (oth sca P hP)).1 hl).1 (fa.sph P hP h (by simp))).1 g gK
    have u2 := (((cmr.2 P hP (oth sc' P hP)).1 hl).1 (f'.sph P hP h (by simp))).1 g gK
    exact mt1.tensor_eq_one_of_eq_one₂ _ _ _ (mt1.tensor_eq_one_of_eq_one₂ _ _ _ u1 u2) ((filT.out P hP h).2.2 hl g hg)
  obtain ⟨Q₀, hQ₀, g, hg, ns⟩ := rich
  have two3 := two_same_of_not_same_smul two dv.max hQ₀ (dv.inv Q₀ hQ₀ g hg) ns
  obtain ⟨B, ow, oa, os, ou⟩ := (hL1 l _ L ι B' _ D Q₀ T₁ (kn big.1) hQ₀ two3 big r₁ t₁ c₁).2 _
    ⟨mt1.isRep_tensor₂ rρ filT.rep, polR, iso_reduction_tensorRep (iso_reduction_tensorRep (ei.mono (Gal_anti leL)) (.refl _ _))
      (TensorProductLifting.Iso.of_eq fun g h => (hred g h).symm), unrR⟩ (fun Q h => (div Q h).1)
    fun Q h => sim Q h (crr Q (r₁.1 Q h) (t₁ Q h))
  obtain ⟨A, rgA, attA, infA, lA⟩ := hUn l (m * m') _ e L M Mt L₂ σ ι e' _ D {P | Same (kp L) Q₀ P} θt Wt χt B B' A₁
    (tn ra r') (tn rb r') har filT on n1 dvL two3 ell hE' ow (fun P hP => by
      by_cases h : P ∈ D
      · exact .inl (dvL.spl P h)
      · exact .inr (os P hP h (by simp))) oa rρ polρ pta.1.1 w0.1.1 a₁
    ⟨Wf, θf, χf, _, filF, aB, fun P h s hs g hg =>
      hθ _ (dv.inv P h s (Gal_anti (inf_le_left.trans leL) hs)) g hg⟩ fun P h => by
        obtain ⟨e₀, ϑ, a, b, c, d, -⟩ := tyK P h
        exact ⟨⟨e₀, ϑ, a, b, c, d⟩, (div P h).2.1, (div P h).2.2, ou P h⟩
  have nz : (Finset.univ.val.map fun j => (((e' : ℤ) - centredTensorWeight m k ub e' j : ℤ) : ℂ)) ≠ 0 := fun z => by
    have c1 : Multiset.card (Finset.univ.val.map fun j => (((e' : ℤ) - centredTensorWeight m k ub e' j : ℤ) : ℂ)) = m ^ 1 * k := by
      rw [Multiset.card_map]; exact Finset.card_fin _
    rw [z] at c1
    exact har.odd.pos.ne' (c1.symm.trans Multiset.card_zero)
  have hu' : (ub = 1 ∧ ua = m * k) ∨ (ub = m * k ∧ ua = 1) := hu.symm.imp (fun x => ⟨x.2, x.1⟩) fun x => ⟨x.2, x.1⟩
  have ptL : PT πaL π'L := ⟨A, ⟨rgA.conjSelfDual₂,
    ((hAt l m L ι πaL (hf m) ra m0 uaL aaL).2.1 m' π'L (hf m') r' A m'0 a'L).2 (e1 ▸ attA), fun φ =>
      PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ _ nz (by
        rw [infA φ, (uAa _).1 fa.ap φ, (uA' _).1 f'.ap φ, wf_tile om ok]
        exact (tile_u hu').symm)⟩, fun P z z' => by
    by_cases h : P ∈ D
    · exact absurd z (noSa P h)
    · obtain ⟨hPm, -⟩ := z
      exact (lA P hPm).1 h (os P hPm h (by simp))⟩
  obtain ⟨Pa, ha, Pb, hb, fr, -, -⟩ := two
  have dP : ∀ P ∈ D, Spl K P ∧ loc K P ≤ Gal L ∧ HasLargePrimeOrderType πa 1 P ∧ HasLargePrimeOrderType π' 1 P := fun P h => by
    obtain ⟨e, ϑ, p, j, -, t⟩ := fa.ty P h
    obtain ⟨e₂, ϑ₂, p₂, j₂, -, t₂⟩ := f'.ty P h
    exact ⟨dv.spl P h, lD P h, ⟨e, ϑ, p, j, p.one_lt.ne', t⟩, ⟨e₂, ϑ₂, p₂, j₂, p₂.one_lt.ne', t₂⟩⟩
  have ua0 : 0 < ua := by
    rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact one_pos
    · exact mul_pos m0 pm.pk.pos
  have ule : m * ua ≤ m ^ 2 * k := by
    rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · nlinarith [pm.pk.pos, m0]
    · exact (by ring : m * (m * k) = m ^ 2 * k).le
  exact (hPde m m' ua (m ^ 2 * k) K L πa π' πaL π'L ![Pa, Pb] pm.pm pm.pm' pm.lt.ne tL inDefiniteUnitaryRange₂ rg' fa.ap f'.ap ua0 ule uaL u'L
    bca bc' fr (Fin.forall_fin_two.2 ⟨dP _ ha, dP _ hb⟩)).2 ptL

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1
variable {l m m' k : ℕ} [Fact l.Prime]

lemma galOver_sup₃ {A B : Fld} (a : GalOver ⊥ A) (b : GalOver ⊥ B) : GalOver ⊥ (A ⊔ B) :=
  ⟨bot_le, fun g hg h hh => mem_Gal_sup.2 ⟨a.2 g hg h (Gal_sup_le_left hh), b.2 g hg h (Gal_sup_le_right hh)⟩⟩

theorem hs_core (hFl : K.Fl) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hSim : K.Sim) (hLg : K.WeakTensorLocalConsequences) (hFill : H.Fill) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hIm : H.ImUp)
    (hUn : H.Uninducing) (hL1 : L1r) (hHtw : M.Htw) (hPbc : M.Pbc) (hPde : M.Pde) {ua ub : ℕ} {K : Fld} [NumberField K]
    {ι : Ql l ≃+* ℂ} {πa πb : Cusp K (Fin m)} {π' : Cusp K (Fin m')} {ra rb : Rep m (Ol l)} {r' : Rep m' (Ol l)}
    {D : Set (Ideal Zb)} (pm : PrimeRankParameters m m' k) (hu : (ua = 1 ∧ ub = m * k) ∨ (ua = m * k ∧ ub = 1)) (dg : IsDivisionPlaceSet l m K D)
    (kD : ∀ P ∈ D, (k : Zb) ∉ P) (fa : IsTypedIwahoriForm πa ua l D ∅) (fb : IsTypedIwahoriForm πb ub l D ∅) (f' : IsTypedIwahoriForm π' (m ^ 2 * k) l D ∅)
    (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (ab : IsAttachedIntegerExponent πb ι (hf m) rb) (a' : IsAttachedIntegerExponent π' ι (hf m') r')
    (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra)) (sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb)) (s' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r'))
    (ei : Iso (Gal K) (red ra) (red rb)) (im : Ims (2 * (m * k)) K ra r') (pt : PT πb π')
    (hi : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K) : PT πa π' := by
  have lp : l.Prime := Fact.out
  obtain ⟨dv, two, hq⟩ := id dg
  obtain ⟨ima, im', irt, bg⟩ := im
  have fdK := fa.rg.fd
  have fK : FiniteDimensional ℚ K := inferInstance
  have m0 : 0 < m := pm.pm.pos
  have m'0 : 0 < m' := pm.pm'.pos
  rw [funext (mt1.red_tensor ra r')] at irt
  have ira := irr_left irt m'0
  have ir' := irr_right irt m0
  have e1 : Iso (Gal K ⊓ Gal (cyc l)) (red ra) (red rb) := ei.mono inf_le_left
  have irb := ira.iso e1
  have imb := imageBigOrPrimeToEll_of_iso ei ima
  have bgb : l ∣ 2 * (m * k) → TameTaylorWilesSystems.IsBigSimpleModCentre (red rb '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) := fun h =>
    big_image_of_iso ei inf_le_left (bg h).1
  have irt' : Irr (Gal K ⊓ Gal (cyc l)) (red (tn rb r')) := by
    rw [funext (mt1.red_tensor rb r')]
    exact irt.iso (iso_tensorRep_of_iso e1 (.refl _ _))
  have cA := fun P hP hl => htU hHtw (u := ua) pm (hu.imp (·.1) (·.1)) dg kD fa aa sa P hP hl hi ima ira fun h => (bg h).1
  have cB := fun P hP hl => htU hHtw (u := ub) pm (hu.symm.imp (·.2) (·.2)) dg kD fb ab sb P hP hl hi imb irb bgb
  obtain ⟨Xa, fXa, gXa, KXa, ka, -, -⟩ := hIm l m K ra fdK aa.1
  obtain ⟨Xb, fXb, gXb, -, kb', -, upb⟩ := hIm l m K rb fdK ab.1
  obtain ⟨Xr, fXr, gXr, -, -, -, upr⟩ := hIm l m' K r' fdK a'.1
  obtain ⟨Xt, fXt, gXt, -, -, -, upt⟩ := hIm l (m * m') K (tn rb r') fdK (mt1.isRep_tensor₂ ab.1 a'.1)
  have hN : m + m' ≤ m * m' * (m ^ 1 * k) := by
    have h1 := pm.pm.two_le
    have h2 := pm.pm'.two_le
    have h3 : 0 < m ^ 1 * k := Nat.mul_pos (pow_pos m0 1) pm.pk.pos
    have a : m + m' ≤ m * m' := by nlinarith
    exact a.trans (Nat.le_mul_of_pos_right _ h3)
  obtain ⟨e', he'⟩ : ∃ e', e' = (m * m' * (m ^ 1 * k) - 1) / 2 - ((m - 1) / 2 + (m' - 1) / 2) := ⟨_, rfl⟩
  have hE : (m - 1) / 2 + (m' - 1) / 2 + e' = (m * m' * (m ^ 1 * k) - 1) / 2 := by omega
  obtain ⟨L, M, Mt, L₂, _, σ, θ, W, χ, T₁, tL, d2, d3, har, lD, hθ, rich, hD, hred, hb, r₁, t₁, c₁, ell, sim⟩ :=
    hsA hFl hSim hFill (m' := m') (e' := e') (uB := fun b => cond b ub ua) (rB := fun b => cond b rb ra)
      (X := ((Xa ⊔ Xb) ⊔ Xr) ⊔ Xt) ι pm fdK dv ⟨_, two.choose_spec.1⟩
      (fun P h => (hq P h).of_dvd (Dvd.dvd.mul_left (dvd_pow_self m (by norm_num)) 4)) kD
      (fun b => by cases b; exacts [aa.1, ab.1])
      (fun b P hP hl => by
        cases b
        · exact cA P hP hl
        · exact cB P hP hl)
      (fd_sup (fd_sup (fd_sup fXa fXb) fXr) fXt) (galOver_sup₃ (galOver_sup₃ (galOver_sup₃ gXa gXb) gXr) gXt)
      (KXa.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
      (fun b g hg => by
        have h1 := Gal_sup_le_left (Gal_sup_le_left hg)
        cases b
        · exact ka g (Gal_sup_le_left h1)
        · exact kb' g (Gal_sup_le_right h1))
  have fLd : FiniteDimensional ℚ L := har.fdL.1.fd
  have : NumberField L := nf L
  have leL := le_of_fieldTower₃ tL
  have leMt := leL.trans (harrisFields_base_le_top har)
  obtain ⟨eb, ib, -⟩ := upb _ L (le_sup_right.trans (le_sup_left.trans le_sup_left)) leL d2
  obtain ⟨er, ir, -⟩ := upr _ L (le_sup_right.trans le_sup_left) leL d2
  obtain ⟨-, -, itL⟩ := upt _ L le_sup_right leL d2
  obtain ⟨-, -, itM⟩ := upt _ Mt le_sup_right leMt d3
  exact hs_L hBc hAt hUp hLo hG hGt hSim hLg hInd hShp hAdq hUn hL1 hPbc hPde (e' := e') (θt := θ true) (θf := θ false)
    (Wt := W true) (Wf := W false) (χt := χ true) (χf := χ false) pm hu dv two fa fb f' aa ab a' sa sb s' ei pt
    (fun P hP hl => (cB P hP hl).1) hE tL har lD hθ rich hD hred (hb true).1 (hb true).2 (hb false).1 (hb false).2
    r₁ t₁ c₁ ell (fun Q h c => sim r' a'.1 Q h c) (fun h z hz => leL (hi h z hz)) (ib imb) (ir im')
    (itL irt') (itM irt') (fun h => eb ▸ bgb (by simpa using h.mul_left 2))
    (fun h => er ▸ (bg (by simpa using h.mul_left 2)).2)

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace mh1

theorem abs_two {Γ : Type} [Group Γ] (H₁ U N : Subgroup Γ) (hU : U ≤ H₁) (hN : N ≤ H₁)
    (par : ∀ x ∈ H₁, ∀ y ∈ H₁, x ∉ U → y ∉ U → x * y ∈ U) (perf : ⁅N, N⁆ = N)
    (odd : ¬ 2 ∣ N.relIndex H₁) : H₁ ≤ U := by
  by_contra hc
  obtain ⟨t, ht, hn⟩ := Set.not_subset.1 hc
  have p1 : ∀ x ∈ H₁, ∀ y ∈ H₁, x ∉ U → y ∈ U → x * y ∉ U := fun x _ y _ a b c => a (by
    simpa using U.mul_mem c (U.inv_mem b))
  have p2 : ∀ x ∈ H₁, ∀ y ∈ H₁, x ∈ U → y ∉ U → x * y ∉ U := fun x _ y _ a b c => b (by
    simpa using U.mul_mem (U.inv_mem a) c)
  have pinv : ∀ x, x ∉ U → x⁻¹ ∉ U := fun x a b => a (by simpa using U.inv_mem b)
  have com : ∀ a ∈ N, ∀ b ∈ N, a * b * a⁻¹ * b⁻¹ ∈ U := fun a ha b hb => by
    have a1 := hN ha
    have b1 := hN hb
    by_cases ca : a ∈ U <;> by_cases cb : b ∈ U
    · exact U.mul_mem (U.mul_mem (U.mul_mem ca cb) (U.inv_mem ca)) (U.inv_mem cb)
    · have s1 := p2 a a1 b b1 ca cb
      exact par _ (H₁.mul_mem (H₁.mul_mem a1 b1) (H₁.inv_mem a1)) _ (H₁.inv_mem b1)
        (p1 _ (H₁.mul_mem a1 b1) _ (H₁.inv_mem a1) s1 (U.inv_mem ca)) (pinv _ cb)
    · have s1 := p1 a a1 b b1 ca cb
      exact U.mul_mem (par _ (H₁.mul_mem a1 b1) _ (H₁.inv_mem a1) s1 (pinv _ ca)) (U.inv_mem cb)
    · have s1 := par a a1 b b1 ca cb
      exact par _ (H₁.mul_mem (H₁.mul_mem a1 b1) (H₁.inv_mem a1)) _ (H₁.inv_mem b1)
        (p2 _ (H₁.mul_mem a1 b1) _ (H₁.inv_mem a1) s1 (pinv _ ca)) (pinv _ cb)
  have NU : N ≤ U := perf ▸ (Subgroup.commutator_le.2 com)
  have two : U.relIndex H₁ = 2 := by
    show (U.subgroupOf H₁).index = 2
    rw [Subgroup.index_eq_two_iff]
    refine ⟨⟨t, ht⟩, fun b => ?_⟩
    by_cases cb : (b : Γ) ∈ U
    · exact .inr ⟨by simpa [Subgroup.mem_subgroupOf] using cb, by
        simpa [Subgroup.mem_subgroupOf] using p2 _ b.2 _ ht cb hn⟩
    · exact .inl ⟨by simpa [Subgroup.mem_subgroupOf] using par _ b.2 _ ht cb hn, by
        simpa [Subgroup.mem_subgroupOf] using cb⟩
  exact odd ⟨N.relIndex U, by rw [← Subgroup.relIndex_mul_relIndex N U H₁ NU hU, two, mul_comm]⟩

section
variable {n : ℕ} {A : Type} [Field A] {H H₂ : Subgroup G} {r : Rep n A}

lemma hom_one (hr : IsHom H r) : r 1 = 1 := by
  have := hr 1 (one_mem _) 1 (one_mem _)
  simpa using this

theorem irr_two (hr : IsHom H r) (le : H₂ ≤ H) (par : ∀ g ∈ H, ∀ h ∈ H, g ∉ H₂ → h ∉ H₂ → g * h ∈ H₂)
    (on : Odd n) (hI : Irr H r) : Irr H₂ r := by
  have mv : ∀ a ∈ H, ∀ b ∈ H, ∀ v, (r a).val *ᵥ ((r b).val *ᵥ v) = (r (a * b)).val *ᵥ v := fun a ha b hb v => by
    rw [Matrix.mulVec_mulVec, hr a ha b hb, Units.val_mul]
  have main : ∀ d, ∀ V : Submodule A (Fin n → A), Module.finrank A V = d → V ≠ ⊥ →
      (∀ h ∈ H₂, ∀ v ∈ V, (r h).val *ᵥ v ∈ V) → V = ⊤ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro V hd hb hV
    by_cases ex : ∃ W : Submodule A (Fin n → A), W < V ∧ W ≠ ⊥ ∧ ∀ h ∈ H₂, ∀ v ∈ W, (r h).val *ᵥ v ∈ W
    · obtain ⟨W, lt, nb, sW⟩ := ex
      have := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt lt) W rfl nb sW
      exact top_le_iff.1 (this ▸ lt.le)
    have mn : ∀ W : Submodule A (Fin n → A), W ≤ V → (∀ h ∈ H₂, ∀ v ∈ W, (r h).val *ᵥ v ∈ W) → W = ⊥ ∨ W = V := by
      intro W hW sW
      by_contra c
      push Not at c
      exact ex ⟨W, lt_of_le_of_ne hW c.2, c.1, sW⟩
    by_cases all : ∀ g ∈ H, g ∈ H₂
    · exact (hI V fun g hg => hV g (all g hg)).resolve_left hb
    push Not at all
    obtain ⟨t, ht, hn⟩ := all
    have hti : t⁻¹ ∈ H := H.inv_mem ht
    have hni : t⁻¹ ∉ H₂ := fun z => hn (by simpa using H₂.inv_mem z)
    let τ : (Fin n → A) ≃ₗ[A] (Fin n → A) := Matrix.toLin'OfInv (M := (r t)⁻¹.val) (M' := (r t).val) (by simp) (by simp)
    have τa : ∀ v, τ v = (r t).val *ᵥ v := fun v => Matrix.toLin'_apply _ _
    let T : Submodule A (Fin n → A) := V.map (τ : (Fin n → A) →ₗ[A] (Fin n → A))
    have memT : ∀ v ∈ V, (r t).val *ᵥ v ∈ T := fun v hv => ⟨v, hv, τa v⟩
    have fT : Module.finrank A T = Module.finrank A V := LinearEquiv.finrank_map_eq τ V
    have out : ∀ g ∈ H, g ∉ H₂ → t⁻¹ * g ∈ H₂ := fun g hg c => par _ hti _ hg hni c
    have fac : ∀ g ∈ H, ∀ v, (r g).val *ᵥ v = (r t).val *ᵥ ((r (t⁻¹ * g)).val *ᵥ v) := fun g hg v => by
      rw [mv t ht _ (H.mul_mem hti hg)]
      simp
    have sT : ∀ h ∈ H₂, ∀ v ∈ T, (r h).val *ᵥ v ∈ T := by
      rintro h hh _ ⟨v, hv, rfl⟩
      have h1 : t⁻¹ * h ∉ H₂ := fun z => hni (by simpa using H₂.mul_mem z (H₂.inv_mem hh))
      have h2 := par _ (H.mul_mem hti (le hh)) _ ht h1 hn
      rw [show (τ : (Fin n → A) →ₗ[A] (Fin n → A)) v = τ v from rfl, τa, mv h (le hh) t ht, fac _ (H.mul_mem (le hh) ht)]
      rw [show t⁻¹ * (h * t) = t⁻¹ * h * t by group]
      exact memT _ (hV _ h2 v hv)
    rcases mn (V ⊓ T) inf_le_left (fun h hh v hv => ⟨hV h hh v hv.1, sT h hh v hv.2⟩) with z | z
    ·
      have st : ∀ g ∈ H, ∀ y ∈ V ⊔ T, (r g).val *ᵥ y ∈ V ⊔ T := fun g hg y hy => by
        obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.1 hy
        rw [Matrix.mulVec_add]
        by_cases c : g ∈ H₂
        · exact Submodule.add_mem _ (Submodule.mem_sup_left (hV g c a ha)) (Submodule.mem_sup_right (sT g c b hb'))
        · refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
          · rw [fac g hg]
            exact memT _ (hV _ (out g hg c) a ha)
          · obtain ⟨v, hv, rfl⟩ := hb'
            rw [show (τ : (Fin n → A) →ₗ[A] (Fin n → A)) v = τ v from rfl, τa, mv g hg t ht]
            exact hV _ (par g hg t ht c hn) v hv
      have tp : V ⊔ T = ⊤ := (hI _ st).resolve_left fun c => hb (by simpa using (sup_eq_bot_iff.1 c).1)
      have e := Submodule.finrank_sup_add_finrank_inf_eq V T
      rw [tp, z, fT] at e
      simp at e
      obtain ⟨w, hw⟩ := on
      omega
    · have VT : V = T := Submodule.eq_of_le_of_finrank_eq (inf_eq_left.1 z) fT.symm
      refine (hI V fun g hg v hv => ?_).resolve_left hb
      by_cases c : g ∈ H₂
      · exact hV g c v hv
      · rw [fac g hg, VT]
        exact memT _ (hV _ (out g hg c) v hv)
  intro V hV
  by_cases hb : V = ⊥
  · exact .inl hb
  · exact .inr (main _ V rfl hb hV)
end

theorem big_two {l n : ℕ} [Fact l.Prime] (hl : l = 2) {H H₂ : Subgroup G} {r : Rep n (kl l)} (hr : IsHom H r) (le : H₂ ≤ H)
    (par : ∀ g ∈ H, ∀ h ∈ H, g ∉ H₂ → h ∉ H₂ → g * h ∈ H₂) (b : TameTaylorWilesSystems.IsBigSimpleModCentre (r '' H)) : r '' H₂ = r '' H := by
  obtain ⟨f, F', N₀, Hs, H₁, X, -, -, -, hS, hH₁, -, hN, -, hidx, perf, -⟩ := b
  have h1 : r 1 = 1 := hom_one hr
  have hinv : ∀ g ∈ H, r g⁻¹ = (r g)⁻¹ := fun g hg => by
    have := hr g hg g⁻¹ (H.inv_mem hg)
    rw [mul_inv_cancel, h1] at this
    exact (inv_eq_of_mul_eq_one_right this.symm).symm
  let U : Subgroup (GL (Fin n) (kl l)) :=
    { carrier := r '' H₂
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, H₂.mul_mem ha hb, hr a (le ha) b (le hb)⟩
      one_mem' := ⟨1, H₂.one_mem, h1⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, H₂.inv_mem ha, hinv a (le ha)⟩ }
  have UU : ∀ g ∈ H₂, r g ∈ U := fun g hg => ⟨g, hg, rfl⟩
  have mS : ∀ x, x ∈ Hs ↔ x ∈ r '' H := fun x => by rw [← hS]; rfl
  let c : GL (Fin n) (kl l) →* GL (Fin n) (kl l) := (MulAut.conj X).toMonoidHom
  have cinj : Function.Injective c := (MulAut.conj X).injective
  have key := abs_two H₁ (U.map c) N₀ (by
      rw [hH₁]
      refine Subgroup.map_mono fun x hx => (mS x).2 ?_
      obtain ⟨g, hg, rfl⟩ := hx
      exact ⟨g, le hg, rfl⟩) hN (by
      rw [hH₁]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ nx ny
      obtain ⟨g, hg, rfl⟩ := (mS x).1 hx
      obtain ⟨h, hh, rfl⟩ := (mS y).1 hy
      have g2 : g ∉ H₂ := fun z => nx ⟨_, UU g z, rfl⟩
      have h2 : h ∉ H₂ := fun z => ny ⟨_, UU h z, rfl⟩
      refine ⟨r g * r h, ?_, map_mul c _ _⟩
      rw [← hr g hg h hh]
      exact UU _ (par g hg h hh g2 h2)) perf (hl ▸ hidx)
  refine le_antisymm (Set.image_mono le) ?_
  rintro _ ⟨g, hg, rfl⟩
  have : c (r g) ∈ H₁ := by
    rw [hH₁]
    exact ⟨r g, (mS _).2 ⟨g, hg, rfl⟩, rfl⟩
  obtain ⟨u, hu, e⟩ := key this
  exact cinj e ▸ hu

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace mh1

section
variable {i : Qb}

lemma mem_Gal_adj {g : G} : g ∈ Gal (IntermediateField.adjoin ℚ {i}) ↔ g i = i := by
  refine ⟨fun h => mem_Gal.1 h i (IntermediateField.subset_adjoin _ _ rfl), fun h => mem_Gal.2 fun x hx => ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h
  | algebraMap x => exact g.commutes x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

lemma sq_cases (hi : i ^ 2 = -1) (g : G) : g i = i ∨ g i = -i := by
  have : (g i) ^ 2 = i ^ 2 := by rw [← map_pow, hi]; simp
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this

lemma int_i (hi : i ^ 2 = -1) : IsIntegral ℤ i :=
  IsIntegral.of_pow (n := 2) (by norm_num) (by rw [hi]; exact isIntegral_one.neg)

def sqrtNegOneInteger (hi : i ^ 2 = -1) : Zb := ⟨i, int_i hi⟩

lemma fix_i (hi : i ^ 2 = -1) {P : Ideal Zb} (hP : P.IsMaximal) (h2 : ((2 : ℕ) : Zb) ∉ P) {g : G}
    (h : g • sqrtNegOneInteger hi - sqrtNegOneInteger hi ∈ P) : g i = i := by
  rcases sq_cases hi g with c | c
  · exact c
  exfalso
  obtain ⟨z, hz⟩ : ∃ z, z = sqrtNegOneInteger hi := ⟨_, rfl⟩
  rw [← hz] at h
  have e : g • z = -z := by rw [hz]; exact Subtype.ext c
  rw [e] at h
  have hzz : z * z = -1 := by
    rw [hz]
    exact Subtype.ext (by
      show i * i = -1
      rw [← pow_two, hi])
  have : ((2 : ℕ) : Zb) = z * (-z - z) := by
    rw [mul_sub, mul_neg, hzz]; push_cast; ring
  exact h2 (this ▸ P.mul_mem_left z h)

end

lemma exists_conj_of (j : Qb →+* ℂ) : ∃ c : G, ∀ z, j (c z) = (starRingEnd ℂ) (j z) := by
  let _ := j.toAlgebra
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  exact ⟨c.restrictNormal Qb, fun z => AlgEquiv.restrictNormal_commutes c Qb z⟩

lemma conj_neg {z : Qb} {a : ℕ} (ha : 0 < a) (hz : z ^ 2 = -(a : Qb)) {c : G} (hc : GreenbergWilesCohomology.Conj c) : c z = -z := by
  obtain ⟨φ, hφ⟩ := hc
  have e : (c z) ^ 2 = z ^ 2 := by rw [← map_pow, hz]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
  · exfalso
    have h1 := hφ z
    rw [h] at h1
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h1.symm
    have h2 : (φ z) ^ 2 = -(a : ℂ) := by rw [← map_pow, hz]; simp
    rw [hr] at h2
    have h3 : r ^ 2 = -(a : ℝ) := by exact_mod_cast h2
    have : (0 : ℝ) < a := by exact_mod_cast ha
    nlinarith [sq_nonneg r]
  · exact h

lemma tr_fix {F : Fld} (fin : FiniteDimensional ℚ F) (h : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal F) : TR F := by
  have := nf F
  refine ⟨fin, ⟨fun v => ?_⟩⟩
  rw [NumberField.InfinitePlace.isReal_iff]
  let φ := v.embedding
  let _ := φ.toAlgebra
  have : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let j : Qb →ₐ[F] ℂ := IsAlgClosed.lift
  obtain ⟨c, hc⟩ := exists_conj_of j.toRingHom
  have cF : c ∈ Gal F := h c ⟨j.toRingHom, hc⟩
  refine RingHom.ext fun x => ?_
  have e : j (algebraMap F Qb x) = φ x := j.commutes x
  have e2 := hc (algebraMap F Qb x)
  rw [show c (algebraMap F Qb x) = algebraMap F Qb x from mem_Gal.1 cF _ x.2] at e2
  show (starRingEnd ℂ) (φ x) = φ x
  rw [← e]
  exact e2.symm


end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace mh1

section
variable {K₁ : Fld} {i : Qb}

lemma fd_le {F N : Fld} (h : F ≤ N) (f : FiniteDimensional ℚ N) : FiniteDimensional ℚ F :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    fun a b e => Subtype.ext (congrArg (fun z : N => (z : Qb)) e)

lemma mem2 {g : G} : g ∈ Gal (K₁ ⊔ IntermediateField.adjoin ℚ {i}) ↔ g ∈ Gal K₁ ∧ g i = i := by
  rw [mem_Gal_sup, mem_Gal_adj]

lemma fd2 (h : Fd K₁) (hi : i ^ 2 = -1) : Fd (K₁ ⊔ IntermediateField.adjoin ℚ {i}) := by
  obtain ⟨hc, ⟨E₀, h0, hE, d, δ, d7, hδ, hδ2⟩, ⟨a, x, nx, hx, hx2⟩⟩ := h
  have le : K₁ ≤ K₁ ⊔ IntermediateField.adjoin ℚ {i} := le_sup_left
  have fK : FiniteDimensional ℚ K₁ := hc.fd
  have fA : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {i}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have f2 : FiniteDimensional ℚ (K₁ ⊔ IntermediateField.adjoin ℚ {i} : Fld) := fd_sup fK fA
  have d0 : 0 < d := by omega
  have δ0 : δ ≠ 0 := fun z => by
    rw [z] at hδ2
    have : (d : Qb) = 0 := by simpa using hδ2.symm
    exact d0.ne' (by exact_mod_cast this)
  have key : ∀ g ∈ Gal (kp (K₁ ⊔ IntermediateField.adjoin ℚ {i})), g ∈ Gal K₁ → g i = i := fun g hg hg1 => by
    have xK : i * δ ∈ (K₁ ⊔ IntermediateField.adjoin ℚ {i} : Fld) :=
      mul_mem ((le_sup_right : _ ≤ K₁ ⊔ IntermediateField.adjoin ℚ {i}) (IntermediateField.subset_adjoin _ _ rfl)) (le (hE hδ))
    have xp : i * δ ∈ kp (K₁ ⊔ IntermediateField.adjoin ℚ {i}) := by
      refine IntermediateField.mem_inf.2 ⟨xK, (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_⟩
      have : Subgroup.closure {c : G | GreenbergWilesCohomology.Conj c} ≤ MulAction.stabilizer G (i * δ) := by
        refine (Subgroup.closure_le _).2 fun c hc => ?_
        refine MulAction.mem_stabilizer_iff.2 ?_
        show c (i * δ) = _
        rw [map_mul, conj_neg (a := 1) one_pos (by simpa using hi) hc, conj_neg d0 hδ2 hc, neg_mul_neg]
      exact MulAction.mem_stabilizer_iff.1 (this hf)
    have e := mem_Gal.1 hg _ xp
    rw [map_mul, mem_Gal.1 hg1 δ (hE hδ)] at e
    exact mul_right_cancel₀ δ0 e
  have key' : ∀ g ∈ Gal (kp (K₁ ⊔ IntermediateField.adjoin ℚ {i})), g ∈ Gal K₁ →
      g ∈ Gal (K₁ ⊔ IntermediateField.adjoin ℚ {i}) := fun g hg h1 => mem2.2 ⟨h1, key g hg h1⟩
  have kpm := Gal_anti (maximalReal_mono le)
  refine ⟨⟨tr_fix (fd_le inf_le_left f2) fun c hc => kb.conj_mem hc, inf_le_left, f2, ?_, ?_, ?_⟩,
    ⟨E₀, h0, hE.trans le, d, δ, d7, hδ, hδ2⟩, ⟨a, x, nx, le hx, hx2⟩⟩
  · intro g hg h' hh gn hn
    have g1 : g ∉ Gal K₁ := fun z => gn (key' g hg z)
    have h1 : h' ∉ Gal K₁ := fun z => hn (key' h' hh z)
    exact key' _ (mul_mem hg hh) (hc.two g (kpm hg) h' (kpm hh) g1 h1)
  · exact fun c h1 m => hc.cx c h1 (Gal_sup_le_left m)
  · exact fun P hP g hg => key' g hg.2 (hc.unr P hP ⟨hg.1, kpm hg.2⟩)

lemma step_i (h : Fd K₁) (hi : i ^ 2 = -1) (ni : i ∉ K₁)
    (sp : ∀ P : Ideal Zb, P.IsMaximal → ((2 : ℕ) : Zb) ∈ P → Spl K₁ P) :
    Step 2 K₁ (K₁ ⊔ IntermediateField.adjoin ℚ {i}) := by
  have ne : -i ≠ i := fun z => by
    have : (2 : Qb) * i = 0 := by linear_combination -z
    have i0 : i ≠ 0 := fun z' => by
      rw [z'] at hi
      norm_num at hi
    simp [i0] at this
  have o1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  refine ⟨h, fd2 h hi, Nat.prime_two, le_sup_left, ⟨fun g => if g i = i then 1 else Multiplicative.ofAdd 1,
    fun a _ b _ => ?_, fun g hg => ?_, ?_⟩, fun P hP => ?_⟩
  · rcases sq_cases hi a with x | x <;> rcases sq_cases hi b with y | y
    · simp [AlgEquiv.mul_apply, x, y]
    · simp [AlgEquiv.mul_apply, x, y, ne, map_neg]
    · simp [AlgEquiv.mul_apply, x, y, ne]
    · simp only [AlgEquiv.mul_apply, x, y, map_neg, neg_neg, if_true, if_neg ne]
      decide
  · rw [mem2]
    by_cases c : g i = i
    · simp [c, hg]
    · simp [c, o1]
  · by_contra z
    push Not at z
    refine ni (mem_of_fixed fun g hg => ?_)
    by_contra c
    exact z g hg (by simp [c])
  · by_cases h2 : ((2 : ℕ) : Zb) ∈ P
    · exact .inl (sp P hP h2)
    · exact .inr fun g hg => mem2.2 ⟨hg.2, fix_i hi hP h2 (mem_Ine.1 hg.1 _)⟩

lemma pow_eq_self_of_sq_eq_neg_one {z : Zb} (hz : z ^ 2 = -1) {q : ℕ} (h : q ≡ 1 [MOD 4]) : z ^ q = z := by
  have h1 : q % 4 = 1 := by simpa [Nat.ModEq] using h
  have h4 : z ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hz]
    norm_num
  rw [← Nat.div_add_mod q 4, h1, pow_add, pow_mul, h4]
  simp

lemma loc_i [NumberField K₁] (hi : i ^ 2 = -1) {P : Ideal Zb} (hP : P.IsMaximal) (h2 : ((2 : ℕ) : Zb) ∉ P)
    (q4 : GaloisComparison.qq K₁ P ≡ 1 [MOD 4]) : loc K₁ P ≤ Gal (K₁ ⊔ IntermediateField.adjoin ℚ {i}) := fun g hg => by
  have := hP
  have fA : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {i}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have f2 : FiniteDimensional ℚ (K₁ ⊔ IntermediateField.adjoin ℚ {i} : Fld) := fd_sup inferInstance fA
  obtain ⟨φ, hφ⟩ := exists_frob K₁ P
  obtain ⟨j, ι, hι, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc (K₁ ⊔ IntermediateField.adjoin ℚ {i}) le_sup_left hφ hg.2 hg.1
  have e1 : φ i = i := by
    refine fix_i hi hP h2 ?_
    have a : φ • sqrtNegOneInteger hi - sqrtNegOneInteger hi ^ GaloisComparison.qq K₁ P ∈ P := hφ.2 (sqrtNegOneInteger hi)
    have hzz : (sqrtNegOneInteger hi) ^ 2 = -1 := Subtype.ext (by
      show i ^ 2 = -1
      exact hi)
    rwa [pow_eq_self_of_sq_eq_neg_one hzz q4] at a
  have e2 : ∀ t : ℕ, (φ ^ t) i = i := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ, AlgEquiv.mul_apply, e1, ih]
  have e3 : ι i = i := fix_i hi hP h2 (mem_Ine.1 hι.1 _)
  have e4 : n i = i := (mem2.1 hn).2
  exact mem2.2 ⟨hg.2, by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e4, e3, e2]⟩
end

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1
variable {l m m' k : ℕ} [Fact l.Prime]

lemma isTypedIwahoriForm_baseChange_of_split (hUp : K.Up) {n u : ℕ} {K K₂ : Fld} [NumberField K] [NumberField K₂] {π : Cusp K (Fin n)}
    {π₂ : Cusp K₂ (Fin n)} {D : Set (Ideal Zb)} (fm : IsTypedIwahoriForm π u l D ∅) (tw : FieldTower₃ K K₂) (u₂ : π₂.Unitary) (bc : IsWeakBaseChangeOf π π₂)
    (dv : IsSplitPlaceSetAwayFromEll l K D) (lD : ∀ P ∈ D, loc K P ≤ Gal K₂) : IsTypedIwahoriForm π₂ u l D ∅ := by
  obtain ⟨-, -, -, -, uR, uA, uP⟩ := hUp n K K₂ π π₂ fm.rg.fd tw fm.rg.conjSelfDual₂.1 u₂ bc
  have le := le_of_fieldTower₃ tw
  refine ⟨uR fm.rg, (uA u).1 fm.ap, fun Q h => ?_, fun P h h' _ => (uP P).2.1 (fm.sph P h h' (by simp)), by simp⟩
  obtain ⟨e, ϑ, p, j, el, it⟩ := fm.ty Q h
  have t2 : Tm K₂ Q e ϑ := by
    have := it.1
    unfold Tm at this ⊢
    rw [inertia_inf_gal_eq_of_decomposition_le le (lD Q h)]
    exact this
  have o2 : orderOf (GaloisComparison.qq K₂ Q : ZMod e) = n := by
    rw [residueCard_eq_of_split₂ le (dv.max Q h) (lD Q h)]
    exact it.2.2.1
  exact ⟨e, ϑ, p, j, el, ((uP Q).2.2.2.2.2.2.2.1 e ϑ it).1 t2 o2⟩

theorem tensorProductExists_of_split_tower (hFl : K.Fl) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hSim : K.Sim) (hLg : K.WeakTensorLocalConsequences) (hFill : H.Fill) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hIm : H.ImUp)
    (hUn : H.Uninducing) (hL1 : L1r) (hHtw : M.Htw) (hPbc : M.Pbc) (hPde : M.Pde) {ua ub : ℕ} {K K₂ : Fld} [NumberField K]
    {ι : Ql l ≃+* ℂ} {πa πb : Cusp K (Fin m)} {π' : Cusp K (Fin m')} {ra rb : Rep m (Ol l)} {r' : Rep m' (Ol l)}
    {D : Set (Ideal Zb)} (pm : PrimeRankParameters m m' k) (hu : (ua = 1 ∧ ub = m * k) ∨ (ua = m * k ∧ ub = 1)) (dg : IsDivisionPlaceSet l m K D)
    (kD : ∀ P ∈ D, (k : Zb) ∉ P) (fa : IsTypedIwahoriForm πa ua l D ∅) (fb : IsTypedIwahoriForm πb ub l D ∅) (f' : IsTypedIwahoriForm π' (m ^ 2 * k) l D ∅)
    (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (ab : IsAttachedIntegerExponent πb ι (hf m) rb) (a' : IsAttachedIntegerExponent π' ι (hf m') r')
    (ei : Iso (Gal K) (red ra) (red rb)) (pt : PT πb π') (tw : FieldTower₃ K K₂) (fd₂ : Fd K₂) (lD : ∀ P ∈ D, loc K P ≤ Gal K₂)
    (im : Ims (2 * (m * k)) K₂ ra r') (hi : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K₂) : PT πa π' := by
  have : FiniteDimensional ℚ K₂ := fd₂.1.fd
  have : NumberField K₂ := nf K₂
  obtain ⟨dv, two, hq⟩ := dg
  have le := le_of_fieldTower₃ tw
  have inDefiniteUnitaryRange₂ := fa.rg
  have rgb := fb.rg
  have rg' := f'.rg
  have fdK := inDefiniteUnitaryRange₂.fd
  have m0 : 0 < m := pm.pm.pos
  have m'0 : 0 < m' := pm.pm'.pos
  have hUa := inDefiniteUnitaryRange₂.conjSelfDual₂.1
  have hUb := rgb.conjSelfDual₂.1
  have hU' := rg'.conjSelfDual₂.1
  obtain ⟨P₀, h0, -⟩ := id two
  have sc : ∀ {n u : ℕ} {π : Cusp K (Fin n)}, 0 < n → IsTypedIwahoriForm π u l D ∅ → IsSupercuspidalAt₂ π P₀ := fun n0 fm => by
    obtain ⟨_, _, _, _, _, t⟩ := fm.ty P₀ h0
    exact isSupercuspidalAt_of_depthZeroType hLo n0 fdK fm.rg.conjSelfDual₂.1 t
  obtain ⟨πa₂, ua₂, bca⟩ := hBc m K K₂ πa P₀ m0 fdK tw hUa (sc m0 fa) (lD _ h0)
  obtain ⟨πb₂, ub₂, bcb⟩ := hBc m K K₂ πb P₀ m0 fdK tw hUb (sc m0 fb) (lD _ h0)
  obtain ⟨π'₂, u'₂, bc'⟩ := hBc m' K K₂ π' P₀ m'0 fdK tw hU' (sc m'0 f') (lD _ h0)
  obtain ⟨im1, im2, irt, bg⟩ := id im
  have aa₂ : IsAttachedIntegerExponent πa₂ ι (hf m) ra := ((hAt l m K ι πa (hf m) ra m0 hUa aa).1 K₂ πa₂ le).1 bca
  have ab₂ : IsAttachedIntegerExponent πb₂ ι (hf m) rb := ((hAt l m K ι πb (hf m) rb m0 hUb ab).1 K₂ πb₂ le).1 bcb
  have a'₂ : IsAttachedIntegerExponent π'₂ ι (hf m') r' := ((hAt l m' K ι π' (hf m') r' m'0 hU' a').1 K₂ π'₂ le).1 bc'
  have e₂ : Iso (Gal K₂) (red ra) (red rb) := ei.mono (Gal_anti le)
  have irt₀ : Irr (Gal K₂ ⊓ Gal (cyc l)) (tn (red ra) (red r')) := by
    rw [← funext (mt1.red_tensor ra r')]; exact irt
  have ira := (irr_left irt₀ m'0).mono (inf_le_left : _ ≤ Gal K₂)
  have ir' := (irr_right irt₀ m0).mono (inf_le_left : _ ≤ Gal K₂)
  have irb := ira.iso e₂
  have irT : Irr (Gal K₂) (gen (tn rb r')) := TensorProductLifting.irr_gen ((irt.iso (iso_reduction_tensorRep (e₂.mono inf_le_left) (.refl _ _))).mono inf_le_left)
  have pt₂ : PT πb₂ π'₂ := (hPbc l m m' K K₂ ι πb π' πb₂ π'₂ (hf m) (hf m') rb r' fdK tw hUb hU' ub₂ u'₂ bcb bc' ab a' irT).2 pt
    fun P z z' => by
      obtain ⟨-, -, -, -, -, -, uPb⟩ := hUp m K K₂ πb πb₂ fdK tw hUb ub₂ bcb
      obtain ⟨-, -, -, -, -, -, uP'⟩ := hUp m' K K₂ π' π'₂ fdK tw hU' u'₂ bc'
      by_cases h : P ∈ D
      · exact .inl ⟨((uPb P).2.2.2.2.2.2.2.2 (lD P h)).1 z, ((uP' P).2.2.2.2.2.2.2.2 (lD P h)).1 z'⟩
      · obtain ⟨hPm, -⟩ := z
        exact .inl ⟨fb.sph P hPm h (by simp), f'.sph P hPm h (by simp)⟩
  have ptA := hs_core hFl hBc hAt hUp hLo hG hGt hSim hLg hFill hInd hShp hAdq hIm hUn hL1 hHtw hPbc hPde pm hu
    (D := D) ⟨mt1.isSplitPlaceSetAwayFromEll_of_le fdK fd₂ le dv, two, fun P h => by rw [residueCard_eq_of_split₂ le (dv.max P h) (lD P h)]; exact hq P h⟩ kD
    (isTypedIwahoriForm_baseChange_of_split hUp fa tw ua₂ bca dv lD) (isTypedIwahoriForm_baseChange_of_split hUp fb tw ub₂ bcb dv lD) (isTypedIwahoriForm_baseChange_of_split hUp f' tw u'₂ bc' dv lD) aa₂ ab₂ a'₂
    (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen ira)) (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen irb)) (AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen ir')) e₂ im pt₂ hi
  obtain ⟨Pa, ha, Pb, hb, fr, -, -⟩ := two
  have dP : ∀ P ∈ D, Spl K P ∧ loc K P ≤ Gal K₂ ∧ HasLargePrimeOrderType πa 1 P ∧ HasLargePrimeOrderType π' 1 P := fun P h => by
    obtain ⟨e, ϑ, p, j, -, t⟩ := fa.ty P h
    obtain ⟨e₂, ϑ₂, p₂, j₂, -, t₂⟩ := f'.ty P h
    exact ⟨dv.spl P h, lD P h, ⟨e, ϑ, p, j, p.one_lt.ne', t⟩, ⟨e₂, ϑ₂, p₂, j₂, p₂.one_lt.ne', t₂⟩⟩
  have ua0 : 0 < ua := by
    rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact one_pos
    · exact mul_pos m0 pm.pk.pos
  have ule : m * ua ≤ m ^ 2 * k := by
    rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · nlinarith [pm.pk.pos, m0]
    · exact (by ring : m * (m * k) = m ^ 2 * k).le
  exact (hPde m m' ua (m ^ 2 * k) K K₂ πa π' πa₂ π'₂ ![Pa, Pb] pm.pm pm.pm' pm.lt.ne tw inDefiniteUnitaryRange₂ rg' fa.ap f'.ap ua0 ule ua₂ u'₂
    bca bc' fr (Fin.forall_fin_two.2 ⟨dP _ ha, dP _ hb⟩)).2 ptA

end mh1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace mh1

theorem two_ext {K₁ : Fld} [NumberField K₁] {z : Qb} {D : Set (Ideal Zb)} (f1 : Fd K₁) (hz : z ^ 2 = -1)
    (sp : ∀ P : Ideal Zb, P.IsMaximal → ((2 : ℕ) : Zb) ∈ P → Spl K₁ P) (mD : ∀ P ∈ D, P.IsMaximal)
    (nD : ∀ P ∈ D, ((2 : ℕ) : Zb) ∉ P) (q4 : ∀ P ∈ D, GaloisComparison.qq K₁ P ≡ 1 [MOD 4]) :
    ∃ K₂, FieldTower₃ K₁ K₂ ∧ Fd K₂ ∧ (∀ y : Qb, y ^ 2 = -1 → y ∈ K₂) ∧ (∀ P ∈ D, loc K₁ P ≤ Gal K₂) ∧ K₁ ≤ K₂ ∧
      ∀ g ∈ Gal K₁, ∀ h ∈ Gal K₁, g ∉ Gal K₂ → h ∉ Gal K₂ → g * h ∈ Gal K₂ := by
  have ys : ∀ {N : Fld}, z ∈ N → ∀ y : Qb, y ^ 2 = -1 → y ∈ N := fun h y hy => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hy.trans hz.symm) with rfl | rfl
    · exact h
    · exact neg_mem h
  by_cases c : z ∈ K₁
  · exact ⟨K₁, .refl, f1, ys c, fun _ _ => loc_le, le_rfl, fun g hg _ _ n => (n hg).elim⟩
  · refine ⟨_, .single ⟨2, step_i f1 hz c sp⟩, fd2 f1 hz,
      ys ((le_sup_right : _ ≤ K₁ ⊔ IntermediateField.adjoin ℚ {z}) (IntermediateField.subset_adjoin _ _ rfl)),
      fun P h => loc_i hz (mD P h) (nD P h) (q4 P h), le_sup_left, fun g hg h hh gn hn => ?_⟩
    have e1 : g z = -z := (sq_cases hz g).resolve_left fun x => gn (mem2.2 ⟨hg, x⟩)
    have e2 : h z = -z := (sq_cases hz h).resolve_left fun x => hn (mem2.2 ⟨hh, x⟩)
    exact mem2.2 ⟨mul_mem hg hh, by rw [AlgEquiv.mul_apply, e2, map_neg, e1, neg_neg]⟩

end mh1

theorem M.hs (hFl : K.Fl) (hBc : K.BaseChangeSupercuspidalSplit) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hG : K.GaloisCompatibilityAwayFromEll) (hGt : K.InertialTypeCompatibility)
    (hSim : K.Sim) (hLg : K.WeakTensorLocalConsequences) (hFill : H.Fill) (hInd : H.Ind) (hShp : H.TensorShapeAtDivisionPlaces) (hAdq : H.TensorAdequacy) (hIm : H.ImUp)
    (hUn : H.Uninducing) (hL1 : L1r) (hHtw : M.Htw) (hPbc : M.Pbc) (hPde : M.Pde) : M.HarrisStepTensorProduct := by
  intro l m m' k ua ub _ K _ ι πa πb π' ra rb r' D pm hu dg kD fa fb f' aa ab a' sa sb s' ei im pt
  by_cases hk : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ K
  · exact mh1.hs_core hFl hBc hAt hUp hLo hG hGt hSim hLg hFill hInd hShp hAdq hIm hUn hL1 hHtw hPbc hPde pm hu dg kD fa fb f'
      aa ab a' sa sb s' ei im pt hk
  push Not at hk
  obtain ⟨l2, z, hz, -⟩ := hk
  obtain ⟨dv, two, hq⟩ := id dg
  have lp : l.Prime := Fact.out
  have fdK := fa.rg.fd
  obtain ⟨ima, im', irt, bg⟩ := im
  obtain ⟨ba, br⟩ := bg (l2 ▸ Dvd.intro _ rfl)
  obtain ⟨Xa, fXa, gXa, KXa, -, -, upa⟩ := hIm l m K ra fdK aa.1
  obtain ⟨Xr, fXr, gXr, -, -, -, upr⟩ := hIm l m' K r' fdK a'.1
  obtain ⟨Xt, fXt, gXt, -, -, -, upt⟩ := hIm l (m * m') K (tn ra r') fdK (mt1.isRep_tensor₂ aa.1 a'.1)
  have gX := mh1.galOver_sup₃ (mh1.galOver_sup₃ gXa gXr) gXt
  have gX' : GalOver (kp K) ((Xa ⊔ Xr) ⊔ Xt) :=
    ⟨inf_le_left.trans (KXa.trans (le_sup_left.trans le_sup_left)), fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
  obtain ⟨B₀, hB₀⟩ := dv.fin
  have hS : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, P.IsMaximal ∧ ¬ Off (insert l B₀) P := by
    rintro P (h | ⟨h, h'⟩)
    · exact ⟨dv.max P h, fun o => hB₀ P h fun p hp => o p (Finset.mem_insert_of_mem hp)⟩
    · exact ⟨h, fun o => o l (Finset.mem_insert_self _ _) lp h'⟩
  have inv : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, ∀ g ∈ Gal (kp K),
      g • P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P} := by
    rintro P (h | ⟨h, h'⟩) g hg
    · exact .inl (dv.inv P h g hg)
    · exact .inr ⟨smul_max g h, mh1.nat_mem_smul.2 h'⟩
  obtain ⟨K₁, t1, f1, -, dj1, s1⟩ := mh1.enlarge hFl fdK (fd_sup (fd_sup fXa fXr) fXt) gX' hS inv
  have le1 := mh1.le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := f1.1.fd
  have : NumberField K₁ := nf K₁
  have lk1 : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P h => (s1 P (.inl h)).2 ▸ loc_le
  obtain ⟨K₂, t2, f2, hi₂, lD, le2, par⟩ := mh1.two_ext (D := D) f1 hz
    (fun P h h' => (s1 P (.inr ⟨h, l2 ▸ h'⟩)).1) dv.max (fun P h => l2 ▸ dv.ne P h)
    (fun P h => by
      rw [mh1.residueCard_eq_of_split₂ le1 (dv.max P h) (lk1 P h)]
      exact (hq P h).of_dvd (Dvd.intro _ rfl))
  obtain ⟨ea, -, -⟩ := upa _ K₁ (le_sup_left.trans le_sup_left) le1 dj1
  obtain ⟨er, -, -⟩ := upr _ K₁ (le_sup_right.trans le_sup_left) le1 dj1
  obtain ⟨-, -, et⟩ := upt _ K₁ le_sup_right le1 dj1
  have sub : Gal K₂ ⊓ Gal (cyc l) ≤ Gal K₁ ⊓ Gal (cyc l) := inf_le_inf_right _ (Gal_anti le2)
  have par' : ∀ g ∈ Gal K₁ ⊓ Gal (cyc l), ∀ h ∈ Gal K₁ ⊓ Gal (cyc l), g ∉ Gal K₂ ⊓ Gal (cyc l) →
      h ∉ Gal K₂ ⊓ Gal (cyc l) → g * h ∈ Gal K₂ ⊓ Gal (cyc l) := fun g hg h hh gn hn =>
    ⟨par g hg.1 h hh.1 (fun x => gn ⟨x, hg.2⟩) (fun x => hn ⟨x, hh.2⟩), mul_mem hg.2 hh.2⟩
  have hom : ∀ {n : ℕ} {ρ : Rep n (Ol l)}, IsRep (Gal K) ρ → IsHom (Gal K₁ ⊓ Gal (cyc l)) (red ρ) := fun h a ha b hb =>
    h.1.red a (Gal_anti le1 ha.1) b (Gal_anti le1 hb.1)
  have bA : TameTaylorWilesSystems.IsBigSimpleModCentre (red ra '' (Gal K₂ ⊓ Gal (cyc l) : Subgroup G)) := by
    have b1 : TameTaylorWilesSystems.IsBigSimpleModCentre (red ra '' (Gal K₁ ⊓ Gal (cyc l) : Subgroup G)) := ea ▸ ba
    rw [mh1.big_two l2 (hom aa.1) sub par' b1]
    exact b1
  have bR : TameTaylorWilesSystems.IsBigSimpleModCentre (red r' '' (Gal K₂ ⊓ Gal (cyc l) : Subgroup G)) := by
    have b1 : TameTaylorWilesSystems.IsBigSimpleModCentre (red r' '' (Gal K₁ ⊓ Gal (cyc l) : Subgroup G)) := er ▸ br
    rw [mh1.big_two l2 (hom a'.1) sub par' b1]
    exact b1
  exact mh1.tensorProductExists_of_split_tower hFl hBc hAt hUp hLo hG hGt hSim hLg hFill hInd hShp hAdq hIm hUn hL1 hHtw hPbc hPde pm hu dg kD fa fb f'
    aa ab a' ei pt (t1.trans t2) f2 (fun P h g hg => lD P h (by rw [(s1 P (.inl h)).2]; exact hg))
    ⟨.inl bA, .inl bR, mh1.irr_two (hom (mt1.isRep_tensor₂ aa.1 a'.1)) sub par' (fa.rg.odd.mul f'.rg.odd) (et irt),
      fun _ => ⟨bA, bR⟩⟩ fun _ => hi₂

end PolarisedDeformation
end
end
