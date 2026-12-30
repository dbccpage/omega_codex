import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.LimitCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.B PadicInt
open ProPGrothendieck.CurveTowers.A.P (Su)
open ProPGrothendieck.CurveTowers.W (Lw)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_surfaceGroup_word_adapted_to_hom {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (S : CuspidalExtension.ProPSurfaceGroup p (g + 2) 0 Q) (τ : Q →ₜ* Multiplicative ℤ_[p]) {d} (h : τ d = ofAdd 1) : ∃ T : CuspidalExtension.ProPSurfaceGroup p (g + 2) 0 Q, ∀ i, τ (T.a i) = 1 ∧ τ (T.b i) = if i = 0 then ofAdd 1 else 1 := by
  have := (padicPowersInProPGroups_holds p).1
  choose X hX using fun x => ((padicPowersInProPGroups_holds p).2.2 Q S.pro x).exists
  have e : ∀ (l : Q →ₜ* Multiplicative ℤ_[p]) x c, toAdd (l (X x c)) = toAdd (l x) * toAdd c := fun l x => DFunLike.congr_fun (((padicPowersInProPGroups_holds p).2.2 _ (padicPowersInProPGroups_holds p).2.1 (l x)).unique (y₁ := l.comp (X x))
    (y₂ := ⟨(AddMonoidHom.mulLeft (toAdd (l x))).toMultiplicative, continuous_const_mul (toAdd (l x))⟩) (congrArg l (hX x)) (mul_one (toAdd (l x))))
  obtain ⟨q, hq⟩ : ∃ q, ∀ l : Q →ₜ* Multiplicative ℤ_[p], toAdd (l q) = S.om l τ := ⟨(List.ofFn fun i => X (S.a i) (τ (S.b i)) * (X (S.b i) (τ (S.a i)))⁻¹).prod, fun l => by
    simp [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod, e, ProPSurfaceGroup.om, sub_eq_add_neg, -List.ofFn_succ]⟩
  obtain ⟨m, hm⟩ := exists_cupForm_eq_eval surfaceGroupBasicProperties_holds S d
  obtain ⟨T, t1, t2⟩ := (finiteOrderExponent_SP_holds p g Q S).1 q m (by
    rw [hq, show S.om m τ = -S.om τ m by simp [ProPSurfaceGroup.om, ← Finset.sum_neg_distrib, mul_comm], hm, h]; exact isUnit_one.neg)
  refine ⟨T, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨l, l1, l2⟩ := exists_padic_character_eq_on_generators surfaceGroupBasicProperties_holds T 0 (Pi.single i 1)
    simpa [ProPSurfaceGroup.om, l1, l2, Pi.single_apply] using ((t2 l τ).trans (hq l).symm).trans (congrArg toAdd (t1 l))
  obtain ⟨l, l1, l2⟩ := exists_padic_character_eq_on_generators surfaceGroupBasicProperties_holds T (Pi.single i 1) 0
  exact toAdd.injective (by simpa [ProPSurfaceGroup.om, l1, l2, Pi.single_apply, apply_ite toAdd, eq_comm] using ((t2 l τ).trans (hq l).symm).trans (congrArg toAdd (t1 l)))
theorem toAdd_commutator_eq_det_of_mem_ker {Q : Type} [Group Q] {χ u : Q →* Multiplicative (ZMod p)} {σ : Q} (c1 : χ σ = ofAdd 1) (u1 : u σ = 1) (a : χ.ker →* Multiplicative (ZMod p)) (h : ∀ x, a (MulAut.conjNormal σ⁻¹ x) = a x * u x) (g k : Q) (z : χ.ker) (e : z = g * k * g⁻¹ * k⁻¹) :
    toAdd (a z) = toAdd (u g) * toAdd (χ k) - toAdd (χ g) * toAdd (u k) := by
  have t : ∀ (n : ℕ) x, a (MulAut.conjNormal (σ⁻¹ ^ n) x) = a x * u x ^ n := fun n x => n.rec (by simp) fun n i => by rw [pow_succ', map_mul, MulAut.mul_apply, h, i, pow_succ, mul_assoc, MulAut.conjNormal_apply, map_mul u, map_mul u, map_inv u, mul_inv_cancel_comm]
  have s : ∀ g, ∃ (x : χ.ker) (n : ℕ), g = x * σ⁻¹ ^ n := fun g => ⟨⟨g * σ ^ (-toAdd (χ g)).val, toAdd.injective (by simp [c1, -ZMod.natCast_val, ZMod.natCast_zmod_val])⟩, (-toAdd (χ g)).val, by simp⟩
  obtain ⟨x, n, rfl⟩ := s g
  obtain ⟨y, m, rfl⟩ := s k
  rw [show z = x * MulAut.conjNormal (σ⁻¹ ^ n) y * MulAut.conjNormal (σ⁻¹ ^ m) x⁻¹ * y⁻¹ from Subtype.ext (by rw [e]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]; group), map_mul a, map_mul a, map_mul a, t, t]
  simp [c1, u1, show χ x = 1 from x.2, show χ y = 1 from y.2]; ring
variable {Y : Su p} {l : Lw Y} {V : Subgroup Y.Q}
theorem layer_condition_congr {d d' : l.U.toSubgroup} {e w} (h : l.IsNormCompatibleCuspidalFamily V d e w) (m : d.1 ∈ V) (m' : d'.1 ∈ V) (t : l.τ d' = l.τ d) : l.IsNormCompatibleCuspidalFamily V d' e w := fun k => by
  have c : ∀ k (n : ℕ), ∀ x ∈ V, x ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ k → e k ((d'.1 ^ n)⁻¹ * x * d'.1 ^ n) = e k ((d.1 ^ n)⁻¹ * x * d.1 ^ n) := fun k n x a b => by
    have u : (d.1 ^ n)⁻¹ * d'.1 ^ n ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ k ⊓ V := ⟨(mem_Lk_iff _ _ _).2 ⟨((d ^ n)⁻¹ * d' ^ n).2, by change _ ∣ (l.τ ((d ^ n)⁻¹ * d' ^ n)).toAdd; simp [t]⟩, V.mul_mem (inv_mem (pow_mem m n)) (pow_mem m' n)⟩
    have f := fun (d : l.U.toSubgroup) (m : d.1 ∈ V) => show (d.1 ^ n)⁻¹ * x * d.1 ^ n ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ k ⊓ V from ⟨conj_mem_characterLevelSubgroup _ _ (pow_mem d.2 n) b, V.mul_mem (mul_mem (inv_mem (pow_mem m n)) a) (pow_mem m n)⟩
    exact add_left_cancel ((((h k).1.2.1.2 _ u _ (f d' m')).symm.trans (congrArg _ (by group))).trans (((h k).1.2.1.2 _ (f d m) _ u).trans (add_comm _ _)))
  exact ⟨(h k).1, (h k).2.1, fun x a => ⟨fun b => by simpa [← show _ = e k (d.1⁻¹ * x * d.1) by simpa using c k 1 x a b] using ((h k).2.2 x a).1 b, fun b => (((h k).2.2 x a).2 b).trans (Finset.sum_congr rfl fun i _ => (c _ _ x a b).symm)⟩⟩
def wholeGroupClassDatum (τ : Y.Q →* Multiplicative ℤ_[p]) (c : Continuous τ) : Lw Y := ⟨⊤, ⊥, τ.comp (Subgroup.subtype _), 0, 0, ⟨bot_le, c.comp continuous_subtype_val, fun d o => (congrArg τ (o : d.1 = 1)).trans τ.map_one⟩, isClosed_singleton, inferInstance⟩
theorem mem_Lk_wholeGroupClassDatum_iff_pow_dvd (τ : Y.Q →* Multiplicative ℤ_[p]) (c) (k d) : d ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ (wholeGroupClassDatum τ c).τ k ↔ (p : ℤ_[p]) ^ k ∣ toAdd (τ d) := (mem_Lk_iff _ _ _).trans ⟨fun o => o.2, fun o => ⟨trivial, o⟩⟩
theorem characterKernel_gl {H : Subgroup Y.Q} {E : Y.Q → ℤ_[p]} (c : ContinuousOn E H) (a : ∀ x ∈ H, ∀ y ∈ H, E (x * y) = E x + E y) : IsClassKillingSubgroup ⊥ H E := ⟨bot_le, ⟨c, a⟩, fun d o => by simpa [show d = 1 from o] using a 1 H.one_mem 1 H.one_mem⟩
theorem exists_Nc_wholeGroupClassDatum_dvd_conj_sub {g} {A B : Fin g → Y.Q} (sf : ProPGrothendieck.IsProPSurfaceGroup p A B) {τ : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous τ) {χ : Y.Q →* Multiplicative (ZMod p)} (lc : IsLocallyConstant χ) {σ d : Y.Q} (c1 : χ σ = ofAdd 1) (u1 : τ σ = 1) (t1 : τ d = ofAdd 1) (t2 : χ d = 1)
    (a : χ.ker →* Multiplicative (ZMod p)) (h : ∀ x, a (MulAut.conjNormal σ⁻¹ x) = a x * ofAdd (toZMod (toAdd (τ x)))) : ∃ e w, (wholeGroupClassDatum τ c).IsNormCompatibleCuspidalFamily χ.ker d e w ∧ ∀ x ∈ χ.ker, (p : ℤ_[p]) ∣ e 0 (σ⁻¹ * x * σ) - (e 0 x + 2 * toAdd (τ x)) := by
  have : Pf Y.Q := {}
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' sf.1
  obtain ⟨T, hT⟩ := exists_surfaceGroup_word_adapted_to_hom ⟨A, B, Fin.elim0, Y.pro, (mul_one _).trans sf.2.1, fun D _ _ o u v w e => by
    simpa only [funext_iff, Function.comp, IsEmpty.forall_iff, and_true] using sf.2.2 D o u v ((mul_one _).symm.trans e)⟩ ⟨τ, c⟩ t1
  replace hT : ∀ i, τ (T.a i) = 1 ∧ τ (T.b i) = if i = 0 then ofAdd 1 else 1 := hT
  let u : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := (toZMod (p := p)).toAddMonoidHom.toMultiplicative
  have z : χ (T.a 0) = 1 := by
    let f : Fin (g + 2) → χ.ker := fun i => ⟨T.a i * T.b i * (T.a i)⁻¹ * (T.b i)⁻¹, by simp [MonoidHom.mem_ker]⟩
    have := congrArg (toAdd ∘ a) (show (List.ofFn f).prod = 1 from Subtype.ext (by rw [SubmonoidClass.coe_list_prod, List.map_ofFn]; exact (mul_one _).symm.trans T.one))
    simpa [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod, -List.ofFn_succ, fun i => toAdd_commutator_eq_det_of_mem_ker (u := u.comp τ) c1 (by simp [u1]) a h _ _ (f i) rfl, hT, u, apply_ite toAdd, apply_ite toZMod] using this
  obtain ⟨P, _, _, _, ⟨S⟩⟩ := everyTypeOccurs_holds p 1 1
  let Z : Su p := { Q := P, g := 1, nn := fun _ => 2, odd := Y.odd, pro := S.pro, sf := ⟨fun _ => le_rfl, (unitriangular_CU_holds p 1 _ P S (by omega)).1,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact S.dense⟩ }
  obtain ⟨τ₀, ⟨b1, b2, -⟩, -⟩ := surfaceUniversalProperty_holds p _ _ _ S _ (padicPowersInProPGroups_holds p).2.1 (fun _ => ofAdd 1) 1 1 (by simp [CuspidalExtension.rel])
  obtain ⟨s₀, ⟨b3, b4, -⟩, -⟩ := surfaceUniversalProperty_holds p _ _ _ S _ (padicPowersInProPGroups_holds p).2.1 1 (fun _ => ofAdd 1) 1 (by simp [CuspidalExtension.rel])
  obtain ⟨π, ⟨p3, p4, -⟩, -⟩ := surfaceUniversalProperty_holds p _ _ _ T P S.pro (fun i => S.b 0 ^ (toAdd (χ (T.a i))).val) (fun i => (if i = 0 then S.a 0 else 1) * S.b 0 ^ (toAdd (χ (T.b i))).val) Fin.elim0 ((mul_one _).trans (List.prod_eq_one (List.forall_mem_ofFn_iff.2 fun i => by
    by_cases o : i = 0
    exacts [by simp [o, z], by simp only [if_neg o]; group])))
  have p1 : ∀ x, τ₀ (π x) = τ x := DFunLike.congr_fun ((surfaceUniversalProperty_holds p _ _ _ T _ (padicPowersInProPGroups_holds p).2.1 _ _ Fin.elim0 (by simp [CuspidalExtension.rel])).unique (y₁ := τ₀.comp π) (y₂ := ⟨τ, c⟩)
    ⟨fun i => by simp [p3, b2], fun i => by by_cases o : i = 0 <;> simp [p4, b1, b2, o], fun i => i.elim0⟩ ⟨fun i => (hT i).1, fun i => (hT i).2, fun i => i.elim0⟩)
  have p2 : ∀ x, u (s₀ (π x)) = χ x := DFunLike.congr_fun ((T.univ _ (IsPGroup.of_card (n := 1) (by simp)) _ _ Fin.elim0 (by simp [CuspidalExtension.rel])).unique (y₁ := u.comp (s₀.comp π).toMonoidHom)
    ⟨C.c1_lc _ (by convert (FreeQuotientUniqueCurveFinGen.a2_op 1).preimage (continuous_toAdd.comp (s₀.comp π).continuous) using 1; exact Set.ext fun x => (FreeQuotientUniqueCurveFinGen.a2_z _).trans (by simp)), fun i => toAdd.injective (by simp [p3, b4, u, -ZMod.natCast_val, ZMod.natCast_zmod_val]),
      fun i => toAdd.injective (by by_cases o : i = 0 <;> simp [p4, b3, b4, u, o, -ZMod.natCast_val, ZMod.natCast_zmod_val]), fun i => i.elim0⟩ ⟨lc, fun _ => rfl, fun _ => rfl, fun i => i.elim0⟩)
  have dv : ∀ x ∈ χ.ker, (p : ℤ_[p]) ^ 1 ∣ toAdd (s₀ (π x)) := fun x o => (pow_one (p : ℤ_[p])).symm ▸ (FreeQuotientUniqueCurveFinGen.a2_z _).1 ((p2 x).trans o)
  obtain ⟨e, w, ⟨A, -⟩, H, -⟩ := W.exists_hom_eq_sum_conj (Y := Z) (r := 0) S (τ := τ₀.toMonoidHom) (s := s₀.toMonoidHom) τ₀.continuous s₀.continuous (fun i => i.elim0) ((p1 d).trans t1) (dv d t2)
  have lk : ∀ k x, x ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ (wholeGroupClassDatum τ c).τ k → (p : ℤ_[p]) ^ k ∣ toAdd (τ₀.toMonoidHom (π x)) := fun k x o => (congrArg (_ ∣ toAdd ·) (p1 x)).mpr ((mem_Lk_wholeGroupClassDatum_iff_pow_dvd τ c k x).1 o)
  refine ⟨fun k x => e k (π x), fun k x => w k (π x), fun k => ⟨characterKernel_gl ((A k).1.comp π.continuous).continuousOn fun x o y _ => (congrArg (e k) (map_mul π x y)).trans (((A k).2.2.1 _ _ (lk k x o.1)).1 (dv x o.2)),
    characterKernel_gl ((A k).2.1.comp π.continuous).continuousOn fun x o y _ => (congrArg (w k) (map_mul π x y)).trans ((A k).2.2.1 _ _ (lk k x o)).2, fun x o => ?_⟩, fun x o => ?_⟩
  · simp only [map_mul π, map_inv π, map_pow π]
    exact ((A k).2.2.2.2 (π x) (dv x o)).imp (· ∘ lk _ x) (· ∘ lk _ x)
  replace H : ∀ g h : Y.Q, (p : ℤ_[p]) ∣ e 0 (π (g * h)) - (e 0 (π g) + e 0 (π h) - 2 * toAdd (s₀ (π g)) * toAdd (τ h)) := fun g h => by rw [map_mul, ← p1]; exact H _ _
  obtain ⟨k, hk⟩ := (FreeQuotientUniqueCurveFinGen.a2_z (toAdd (s₀ (π σ)) - 1)).1 (by rw [map_sub, map_one, sub_eq_zero]; exact congrArg toAdd ((p2 σ).trans c1))
  have := H σ (σ⁻¹ * x * σ)
  rw [← mul_assoc, mul_inv_cancel_left, show τ (σ⁻¹ * x * σ) = τ x by simp] at this
  convert ((H x σ).sub this).add (dvd_mul_right _ (2 * k * toAdd (τ x))) using 1
  rw [u1, toAdd_one]; linear_combination (2 * toAdd (τ x)) * hk
end ProPGrothendieck.CurveTowers.V
