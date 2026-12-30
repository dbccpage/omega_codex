import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients

noncomputable section
namespace ProPGrothendieck.ProPGroupsOfCurves
open AbsoluteGrothendieck ProPGrothendieck.OpenImageReduction ProPGrothendieck.FinitelyGeneratedFields PadicInt Multiplicative
variable {p : ℕ} [Fact p.Prime] {Q I : Type} [Group Q] [TopologicalSpace Q] {γ : I → Q}
def isAbelianizationBasis (p : ℕ) (γ : I → Q) : Prop := ∀ (A : Type) [CommGroup A] [Finite A] (n : ℕ), Nat.card A = p ^ n → ∀ α : I → A,
  ∃! t : Q →* A, IsLocallyConstant t ∧ t ∘ γ = α
theorem mem_singleton_of_prime_dvd_prime_pow {m n : ℕ} (e : m = p ^ n) (q : ℕ) (hq : q.Prime) (d : q ∣ m) : q ∈ ({p} : Set ℕ) :=
  (Nat.prime_dvd_prime_iff_eq hq Fact.out).1 (hq.dvd_of_dvd_pow (e ▸ d))
theorem isAbelianizationBasis_of_SfS {g : ℕ} {a b : Fin g → Q} (h : SfS {p} a b) : isAbelianizationBasis p (Sum.elim a b) := fun A _ _ _ e α => by
  simpa only [funext_iff, Sum.forall, Function.comp, Sum.elim_inl, Sum.elim_inr] using h.2.2 A (mem_singleton_of_prime_dvd_prime_pow e) (α ∘ .inl) (α ∘ .inr) (et_rel_comm _ _)
theorem exists_padic_character_of_isAbelianizationBasis (H : isAbelianizationBasis p γ) (α : I → ℤ_[p]) : ∃ l : Q →* Multiplicative ℤ_[p], Continuous l ∧ ∀ i, (l (γ i)).toAdd = α i := by
  have h := fun n => H (Multiplicative (ZMod (p ^ n))) n (Nat.card_zmod _) fun i => ofAdd (toZModPow n (α i))
  choose t t1 t2 using fun n => (h n).exists
  choose z hz using fun q : Q => et_lim (fun n => (t n q).toAdd) fun n => congrArg toAdd (DFunLike.congr_fun ((h n).unique
    (y₁ := (AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom).comp (t (n + 1)))
    ⟨(t1 (n + 1)).comp _, by
      rw [MonoidHom.coe_comp, Function.comp_assoc, t2]
      exact funext fun i => congrArg ofAdd (cast_toZModPow n (n + 1) n.le_succ _)⟩ ⟨t1 n, t2 n⟩) q)
  refine ⟨.mk' (fun q => ofAdd (z q)) fun q r => congrArg ofAdd (show z _ = z q + z r from ext_of_toZModPow.1 fun n => by simp [hz]),
    continuous_ofAdd.comp ((et_cont_iff z).2 fun n => ?_), fun i => ext_of_toZModPow.1 fun n => (hz _ n).trans (congrArg toAdd (congrFun (t2 n) i))⟩
  simp only [hz]
  exact (t1 n).comp _
def multiplicativeToZMod (p : ℕ) [Fact p.Prime] : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := AddMonoidHom.toMultiplicative (toZMod (p := p)).toAddMonoidHom
theorem isLocallyConstant_multiplicativeToZMod : IsLocallyConstant (multiplicativeToZMod p) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [continuous_toAdd.continuousAt.eventually (Metric.ball_mem_nhds x.toAdd one_pos)] with y hy
  refine congrArg ofAdd ((RingHom.sub_mem_ker_iff toZMod).1 ?_)
  rw [ker_toZMod]
  exact mem_nonunits.2 (by rwa [← dist_eq_norm])
theorem exists_padic_lift_of_character_mod_p (h : IsSurfaceOrFreeProSigma {p} Q) (κ : Q →* Multiplicative (ZMod p)) (c : IsLocallyConstant κ) :
    ∃ l : Q →* Multiplicative ℤ_[p], Continuous l ∧ (multiplicativeToZMod p).comp l = κ := by
  obtain ⟨I, γ, H⟩ : ∃ (I : Type) (γ : I → Q), isAbelianizationBasis p γ :=
    h.elim (fun ⟨_, _, _, h⟩ => ⟨_, _, isAbelianizationBasis_of_SfS h⟩) fun ⟨_, a, h⟩ => ⟨_, a, fun A _ _ _ e => h.2 A (mem_singleton_of_prime_dvd_prime_pow e)⟩
  obtain ⟨l, l1, l2⟩ := exists_padic_character_of_isAbelianizationBasis H fun i => ((κ (γ i)).toAdd.val : ℕ)
  exact ⟨l, l1, (H _ 1 (by simp) (κ ∘ γ)).unique ⟨isLocallyConstant_multiplicativeToZMod.comp_continuous l1, funext fun i => by simp [multiplicativeToZMod, l2]⟩ ⟨c, rfl⟩⟩
def padicCharacterModule (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] : Submodule ℤ_[p] (G → ℤ_[p]) where
  carrier := {f | Continuous f ∧ ∀ x y, f (x * y) = f x + f y}
  add_mem' a b := ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  zero_mem' := ⟨continuous_zero, by simp⟩
  smul_mem' c _ a := ⟨a.1.const_smul c, fun x y => by simp only [Pi.smul_apply, a.2, smul_add]⟩
def padicCharacterHom {f : Q → ℤ_[p]} (h : f ∈ padicCharacterModule p Q) : Q →* Multiplicative ℤ_[p] := .mk' (fun x => ofAdd (f x)) fun x y => congrArg ofAdd (h.2 x y)
theorem toAdd_mem_padicCharacterModule {l : Q →* Multiplicative ℤ_[p]} (c : Continuous l) : (fun x => (l x).toAdd) ∈ padicCharacterModule p Q := ⟨c, l.map_mul⟩
theorem xc : CharactersExtendAndSeparate := by
  classical
  rintro p _ _ Q _ _ _ _ _ _ hQ rfl
  refine ⟨fun h => ?_, fun g a b h => ?_⟩
  · have cl : ∀ O : Subgroup Q, IsOpen (O : Set Q) → IsSurfaceOrFreeProSigma {p} O := fun O o => h.imp (fun ⟨g, a, b, h⟩ =>
      (sc p _ ℚ ℚ Q Q (.id Q) 1 ⟨hQ, continuous_id, fun _ _ => id, by ext; simp⟩ g a b O h o).imp
        fun _ => Exists.imp fun _ => Exists.imp fun _ => And.left) fun ⟨r, a, h⟩ => ⟨_, (sf p _ Q hQ O o).2 r a h⟩
    refine ⟨fun N ⟨s, hs⟩ => ?_, fun x n => ?_⟩
    · have hsN : (s : Set Q) ⊆ N := fun x hx => hs ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
      have dn := fun Z c h (y : N) => mem_of_mem_topologicalClosure_of_isClosed (U := N) (hs ▸ Subgroup.isClosed_topologicalClosure _) s hsN Z c h y (hs ▸ y.2)
      let X := {χ : N →* Multiplicative (ZMod p) // IsLocallyConstant χ}
      have : Finite X := Finite.of_injective (fun (χ : X) (x : s) => χ.1 ⟨x, hsN x.2⟩) fun χ χ' e =>
        Subtype.ext (MonoidHom.ext (dn (χ.1.eqLocus χ'.1) (show IsClosed {x | χ.1 x = χ'.1 x} by
          simpa [div_eq_one] using (χ.2.div χ'.2).isClosed_fiber 1) fun u hu => congrFun e ⟨u, hu⟩))
      choose V κ v1 v2 v3 v4 using fun χ : X => exists_open_extension_of_locallyConstant_hom₂ N χ.1 χ.2
      have o : IsOpen ((⨅ χ, V χ : Subgroup Q) : Set Q) := by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite v1
      refine ⟨_, le_iInf v2, o, fun l c => ?_⟩
      have fg : Module.Finite ℤ_[p] (padicCharacterModule p N) := .of_injective ((LinearMap.funLeft _ _ fun x : s => (⟨x, hsN x.2⟩ : N)).domRestrict _)
        ((injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (funext (dn (padicCharacterHom f.2).ker (isClosed_singleton.preimage f.2.1)
          fun u hu => congrFun e ⟨u, hu⟩)))
      refine (Submodule.le_of_le_smul_of_le_jacobson_bot
        (N := (padicCharacterModule p _).map (LinearMap.funLeft _ _ (Subgroup.inclusion (le_iInf v2)))) (Module.Finite.iff_fg.1 fg)
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge (fun f hf => ?_) (toAdd_mem_padicCharacterModule c)).elim fun m k => ⟨padicCharacterHom k.1, k.1.1, MonoidHom.ext (congrFun k.2)⟩
      let χ : X := ⟨(multiplicativeToZMod p).comp (padicCharacterHom hf), isLocallyConstant_multiplicativeToZMod.comp_continuous hf.1⟩
      obtain ⟨m, m1, m2⟩ := exists_padic_lift_of_character_mod_p (cl _ o) ((κ χ).comp (Subgroup.inclusion (iInf_le _ χ)))
        ((v3 χ).comp_continuous (continuous_inclusion (iInf_le V χ)))
      have k := sub_mem hf (toAdd_mem_padicCharacterModule (l := m.comp (Subgroup.inclusion (le_iInf v2))) (m1.comp (continuous_subtype_val.subtype_mk _)))
      choose w hw using fun y : N => Ideal.mem_span_singleton.1 (maximalIdeal_eq_span_p.le (ker_toZMod.le ((RingHom.sub_mem_ker_iff toZMod).2
        (((DFunLike.congr_fun m2 (Subgroup.inclusion (le_iInf v2) y)).trans (v4 χ y _)).symm : toZMod (f y) = toZMod (m _).toAdd))))
      have p0 : (p : ℤ_[p]) ≠ 0 := NeZero.ne _
      refine Submodule.mem_sup.2 ⟨_, ⟨_, toAdd_mem_padicCharacterModule m1, rfl⟩, (p : ℤ_[p]) • w, Submodule.smul_mem_smul (maximalIdeal_eq_span_p.ge (Ideal.mem_span_singleton_self _))
        ⟨((continuous_const_mul _).isClosedEmbedding (mul_right_injective₀ p0)).isEmbedding.continuous_iff.2 (k.1.congr hw),
          fun x y => mul_left_cancel₀ p0 ?_⟩, funext fun y => (sub_eq_iff_eq_add'.1 (hw y)).symm⟩
      rw [mul_add, ← hw, ← hw, ← hw]
      exact k.2 x y
    · obtain ⟨χ, c, ⟨_, i, rfl⟩, y⟩ := exists_locallyConstant_zmod_character_ne_one (p := p) (fun U o _ => have := U.quotient_finite_of_isOpen o
        ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Subgroup.index_ne_zero_of_finite (hQ.2.2 ⟨⟨U, o⟩, ‹_›⟩ _)⟩) (Subgroup.zpowers_ne_bot.2 n)
      obtain ⟨U, κ, o, le, v3, v4⟩ := exists_open_extension_of_locallyConstant_hom₂ _ χ c
      obtain ⟨m, m1, rfl⟩ := exists_padic_lift_of_character_mod_p (cl _ o) κ v3
      refine ⟨U, le (Subgroup.mem_zpowers x), m, o, m1, fun e => y ((v4 _ (le ⟨i, rfl⟩)).symm.trans ?_)⟩
      rw [show (⟨_, le ⟨i, rfl⟩⟩ : U) = ⟨x, le (Subgroup.mem_zpowers x)⟩ ^ i from Subtype.ext rfl, map_zpow, MonoidHom.comp_apply, e, map_one, one_zpow]
  let o : Fin g := ⟨0, by have := h.1; omega⟩
  refine ⟨fun r c f => ?_, fun W z e => by_contra fun n => ?_⟩
  · have : Finite (etH (ZMod p)) := Finite.of_equiv _ (quintupleCoordinates _).symm
    have c4 : Nat.card (Multiplicative (ZMod p × ZMod p × ZMod p × ZMod p)) = p ^ 4 := by simp; ring
    obtain ⟨v, ⟨v1, v2, v3⟩, -⟩ := h.2.2 _ (mem_singleton_of_prime_dvd_prime_pow c4) (fun i => ofAdd (if i = o then 1 else 0, 0, 0, 0)) (fun _ => ofAdd (0, 0, 1, 0)) (et_rel_comm _ _)
    obtain ⟨t, ⟨t1, t2⟩, -⟩ := f (etH (ZMod p)) (mem_singleton_of_prime_dvd_prime_pow (n := 5) (by rw [Nat.card_congr (quintupleCoordinates _)]; simp; ring))
      fun i => ⟨(v (c i)).toAdd.1, (v (c i)).toAdd.2.1, (v (c i)).toAdd.2.2.1, (v (c i)).toAdd.2.2.2, 0⟩
    obtain rfl : etP.comp t = v := (f _ (mem_singleton_of_prime_dvd_prime_pow c4) (v ∘ c)).unique ⟨t1.comp etP, funext fun i => congrArg etP (congrFun t2 i)⟩ ⟨v1, rfl⟩
    simpa [show ∀ i, etP (t (a i)) = _ from congrFun v2, show ∀ i, etP (t (b i)) = _ from congrFun v3, formOnQuadruples] using
      (et_rel (t ∘ a) (t ∘ b)).1 (by rw [et_rel_map, h.2.1, map_one])
  push Not at n
  have k : ∀ f ∈ padicCharacterModule p Q, f z = 0 → ∀ x, f x = 0 := fun f hf f0 x => (Subgroup.topologicalClosure_minimal _
    (sup_le (n (padicCharacterHom hf) hf.1) (Subgroup.zpowers_le.2 f0)) (isClosed_singleton.preimage hf.1) (e.ge trivial) : x ∈ (padicCharacterHom hf).ker)
  obtain ⟨l, l1, l2⟩ := exists_padic_character_of_isAbelianizationBasis (isAbelianizationBasis_of_SfS h) (Sum.elim 1 0)
  obtain ⟨m, m1, m2⟩ := exists_padic_character_of_isAbelianizationBasis (isAbelianizationBasis_of_SfS h) (Sum.elim 0 1)
  refine one_ne_zero ((m2 (.inr o)).symm.trans (k _ (toAdd_mem_padicCharacterModule m1) ?_ _))
  simpa [show (l (a o)).toAdd = 1 from l2 (.inl o), show (m (a o)).toAdd = 0 from m2 (.inl o)] using
    k _ (sub_mem (Submodule.smul_mem _ (m z).toAdd (toAdd_mem_padicCharacterModule l1)) (Submodule.smul_mem _ (l z).toAdd (toAdd_mem_padicCharacterModule m1))) (by simp [mul_comm]) (a o)
end ProPGrothendieck.ProPGroupsOfCurves
