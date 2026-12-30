import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.ExteriorFunctional
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.OneModule
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.CyclicPatchedModules.ExteriorSigns
open CategoryTheory Ideal
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {r p q : ℕ} {E X : Cx A} {Φ : Frame r E X}
  {u dL : Fin (r + 1) → A} {σ : Fin (r + 1)} {g j i : ℤ} {𝔯 𝔞 𝔟 : Ideal A} {L : Bool → A} {v : E.X j} {L' : A}
  {Z : Bool → (E ⟶ E)} {dZ : Fin (r + 1) → (E ⟶ E)}
local notation "P" => spanPSupIU p u
local notation "y₀" => Frame.i₀ Φ j (j - g - r) v

theorem lift_cyc (hu : IsUnits p q u σ) (ff : IsTermwiseFiniteFree X) (h : ∀ k > i, cyc X P k ≤ boundary₂ X P k) (e : 𝔟 = ParameterIdeal u ∨ 𝔟 = P) {x : X.X i}
    (hx : x ∈ cyc X 𝔟 i) : ∃ z ∈ cyc X ⊥ i, cl 𝔟 x = cl 𝔟 z := by
  obtain ⟨z, hz, b, hb, rfl⟩ := Submodule.mem_sup.1 (((hu.top_lift ff h).2 i le_rfl 𝔟 e).1 hx)
  exact ⟨z, hz, cl_eq.2 (by simpa)⟩

theorem cycles_le_boundaries_parameterIdeal (hu : IsUnits p q u σ) (ff : IsTermwiseFiniteFree X) (h : ∀ k ≥ i, cyc X P k ≤ boundary₂ X P k) : cyc X (ParameterIdeal u) i ≤ boundary₂ X (ParameterIdeal u) i := by
  have t := hu.top_lift (k := i - 1) ff fun k c => h k (by omega)
  exact (t.2 i (by omega) _ (.inl rfl)).1.trans (sup_le ((t.1 i (by omega)).trans (bdy_le_bdy_of_le bot_le)) le_rfl)

theorem Gen.top {z : X.X i} (G : Gen ⊥ z 𝔞) (hu : IsUnits p q u σ) (ff : IsTermwiseFiniteFree X) (h : ∀ k > i, cyc X P k ≤ boundary₂ X P k)
    (e : 𝔟 = ParameterIdeal u ∨ 𝔟 = P) : Gen 𝔟 z (𝔞 ⊔ 𝔟) := by
  refine ⟨cyc_mono bot_le G.mem, fun hx => ?_, fun {a} => smul_cl_eq_zero.trans ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨y, hy, f⟩ := lift_cyc hu ff h e hx
    exact (G.gen hy).imp fun a ha => f.trans (cl_smul_mono bot_le ha)
  · have le : boundary₂ X ⊥ i ⊔ 𝔟 • cyc X ⊥ i ≤ (𝔟 • Submodule.span A {cl ⊥ z}).comap (cl ⊥) := by
      refine sup_le (fun x hx => by simp [cl_eq_zero.2 hx]) (Submodule.smul_le.2 fun b hb x hx => ?_)
      rw [Submodule.mem_comap, map_smul]
      exact Submodule.smul_mem_smul hb (Submodule.mem_span_singleton.2 ((G.gen hx).imp fun _ => Eq.symm))
    obtain ⟨b, hb, f⟩ := Submodule.mem_smul_span_singleton.1
      (le (((hu.top_lift ff h).2 i le_rfl 𝔟 e).2 ⟨Submodule.smul_mem _ a G.mem, ha⟩))
    rw [map_smul] at f
    exact Submodule.mem_sup.2 ⟨_, G.eq.1 f.symm, b, hb, by simp⟩
  · obtain ⟨c, hc, b, hb, rfl⟩ := Submodule.mem_sup.1 ha
    rw [add_smul]
    exact add_mem (bdy_le_bdy_of_le bot_le (smul_cl_eq_zero.1 (G.ann.2 hc))) (smul_mem_boundaries hb _)

theorem acyclic (h : Φ.Over p q u σ g j 𝔯 L dL) (hp : Reg 𝔯 (p : A)) (hL : IsUnit (L false)) (i : ℤ) : cyc X ⊥ i ≤ boundary₂ X ⊥ i := by
  obtain ⟨v, Z, dZ, C⟩ := exists_exteriorFunctional_data h hp fun _ => (unit_mul_mem_iff_mem _ hL).1
  exact (h.units.top_lift (k := i - 1) h.cut.ffX fun i _ => C.acyc (hL.smul_eq_zero.1 (C.y_ann self_mem)) i).1 i (by omega)

theorem exists_map_some {η : List (Cap r)} (h : none ∉ η) : ∃ l : List (Fin (r + 1)), l.map some = η := by
  change η ∈ Set.range (List.map some)
  rw [Set.range_list_map]
  rintro (_ | a) m
  exacts [absurd m h, ⟨a, rfl⟩]

namespace Ctx
variable (C : Ctx p q Φ u dL σ g 𝔯 L v Z dZ) (d : IsSimple p σ 𝔯 (L false) L' dL) (hq : L true - L false - q * L' ∈ 𝔯)
include C

theorem above : ∀ i > j - g, cyc X P i ≤ boundary₂ X P i := fun i c _ hx => C.detect hx fun η e => by have := deg_nonneg η; omega

include d hq

theorem y_ne : cl P y₀ ≠ 0 := fun h => by
  obtain ⟨b, hb, B⟩ := C.point
  have h1 := C.beta_zero le_rfl C.genI B (cl_eq_zero.2
    (cycles_le_boundaries_parameterIdeal C.hyp.units C.hyp.cut.ffX (fun k _ => C.acyc h k) (hom_cyc _ (hom_cyc _ hb))))
  obtain ⟨e, he⟩ := C.hyp.units.pow
  have h2 := reg_pow (reg_swap C.reg_p C.reg_L) (e + 1) L'
    (mem_of_eq (sub_mem (sub_mem h1 self_mem) (mem_sup_left hq)) (by rw [he]; push_cast; ring))
  exact d.ne (by rw [sup_pair, sup_right_comm]; exact mem_sup_left h2)

theorem exists_one : ∃ x ∈ cyc X P (j - g), Beta Φ v (L false) P x 1 := by
  obtain ⟨a, -, ha⟩ := d.unit
  obtain ⟨η, e, hη⟩ := exists_word ha
  obtain ⟨c, B, hc⟩ := C.mirror e
  have : IsUnit c := (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := c) (b := -(c - ∑ a, alt (some a :: η) • dL a))
    (by rwa [neg_sub, add_sub_cancel])).resolve_right fun h => C.y_ne d hq (((IsUnit.neg_iff _).1 h).smul_eq_zero.1 hc)
  obtain ⟨c', e'⟩ := this.exists_left_inv
  exact ⟨_, Submodule.smul_mem _ c' ((isCh_deg_word C.laws.capX_isChainMap η).map_cyc C.y_cyc (j - g)), e' ▸ B.smul c'⟩

theorem beta_word {η : List (Cap r)} (e : deg η = r) :
    Beta Φ v (L false) P (word Φ.capX η _ (j - g) y₀) (∑ a, alt (some a :: η) • dL a) := by
  obtain ⟨c, B, hc⟩ := C.mirror e
  obtain ⟨x, hx, B1⟩ := C.exists_one d hq
  exact B.change C.generator_sup_span_prime (mem_of_eq (C.beta_zero le_sup_right C.generator_sup_span_prime (B1.smul _) ((map_smul _ _ _).trans (C.kills hc hx))))

theorem exterior : IsExterior p u Φ.capX (j - g) (𝔯 ⊔ span {(p : A), L false}) dL := by
  rw [sup_pair]
  obtain ⟨x, hx, B⟩ := C.exists_one d hq
  refine ⟨fun a => C.laws.capX_isChainMap (some a), C.laws.deriv, ⟨C.above, x, hx, fun z hz => ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩,
    _, C.y_cyc, fun a h => smul_cl_eq_zero.1 (C.y_ann h), ?_, fun i z hz => ?_⟩
  · obtain ⟨w, hw, e⟩ := C.surj hz
    obtain ⟨a, ha⟩ := C.generator_sup_span_prime.gen (C.Theta_isChainMap.map_cyc hw j)
    refine ⟨a, C.detect (sub_mem hz (Submodule.smul_mem _ _ hx)) fun η c => ?_⟩
    obtain rfl : η = [] := List.length_eq_zero_iff.1 (by have := deg_eq η; omega)
    simpa using (Beta.intro hw e ha).sub (B.smul a)
  · exact mem_of_eq (C.beta_zero le_sup_right C.generator_sup_span_prime (B.smul a) (cl_eq_zero.2 h))
  · exact smul_cl_eq_zero.1 (C.kills (C.y_ann h) hx)
  · refine C.detect (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ((C.laws.capX_isChainMap _).map_cyc C.y_cyc _ rfl)) fun η c => ?_
    rw [map_sum, ← sum_alt_alt (η := η) (by have := deg_eq η; omega) dL]
    refine Beta.sum _ fun b => ?_
    have := C.beta_word d hq (η := η ++ [some b]) (by simp; omega)
    rw [word_append_at _ _ _ (j - g - r + 1) _ (by simp) c, word_singleton] at this
    rw [map_smul]; exact this.smul _
  · rw [← Submodule.comap_map_mkQ, Submodule.mem_comap]
    refine C.spans hz _ fun η c => ?_
    by_cases m : none ∈ η
    · rw [cl_eq_zero.2 (C.detect ((isCh_deg_word C.laws.capX_isChainMap η).map_cyc C.y_cyc i) fun η' c' => ?_)]
      · exact zero_mem _
      have e : deg (η' ++ η) = r := by rw [deg_append]; omega
      have := C.beta_word d hq e
      rwa [word_append_at _ _ _ i _ c c', Finset.sum_eq_zero] at this
      intro a _
      have := List.count_pos_iff.2 (List.mem_append_right η' m)
      rw [deg_eq] at e
      rw [alt_short (by rw [List.length_cons]; omega), zero_smul]
    · obtain ⟨l, rfl⟩ := exists_map_some m
      exact ⟨_, Submodule.subset_span ⟨l, by simpa using c, rfl⟩, rfl⟩

variable {z : X.X (j - g)}

theorem beta_gen (G : Gen ⊥ z 𝔞) : ∃ w ∈ cyc Φ.W (ParameterIdeal u) (j - g), ∃ c : A, IsUnit c ∧
    cl (ParameterIdeal u) z = cl (ParameterIdeal u) (Φ.proj.f _ w) ∧ cl (ParameterIdeal u) (Φ.Θ _ j w) = c • cl (ParameterIdeal u) v := by
  obtain ⟨w, hw, e⟩ := (C.hyp.cut.tri (ParameterIdeal u)).surj (j - g) (fun b hb _ =>
    cycles_le_boundaries_parameterIdeal C.hyp.units (C.hyp.cut.ffB _) (fun k c => C.ends_above _ k (by omega)) hb) z (cyc_mono bot_le G.mem)
  obtain ⟨c, hc⟩ := C.genI.gen (C.laws.Theta_isChainMap.map_cyc hw j)
  refine ⟨w, hw, c, ?_, cl_eq.2 e, hc⟩
  obtain ⟨x, hx, B⟩ := C.exists_one d hq
  obtain ⟨a, ha⟩ := (G.top C.hyp.units C.hyp.cut.ffX C.above (.inr rfl)).gen hx
  have := C.beta_rel le_sup_right C.generator_sup_span_prime B ((Beta.intro hw (cl_eq.2 e) hc).mono le_sup_right) ha
  refine isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_one_sub_self (a * c)).resolve_right fun h => d.ne ?_)
  rw [sup_pair, eq_top_of_isUnit_mem _ this h]; trivial

theorem sup_parameterIdeal_eq_sup_span (G : Gen ⊥ z 𝔞) : 𝔞 ⊔ ParameterIdeal u = 𝔯 ⊔ span {L false} := by
  obtain ⟨w, hw, c, un, e, hc⟩ := C.beta_gen d hq G
  have GI := G.top C.hyp.units C.hyp.cut.ffX C.above (.inl rfl)
  have GP := G.top C.hyp.units C.hyp.cut.ffX C.above (.inr rfl)
  have le : 𝔞 ⊔ ParameterIdeal u ≤ 𝔯 ⊔ span {L false} := fun a ha => (mul_unit_mem_iff_mem _ un).1
    (C.beta_zero le_rfl C.genI ((Beta.intro hw e hc).smul a) (by rw [map_smul, GI.ann.2 ha]))
  refine le.antisymm (nakayama C.hyp.units.p_mem (reg_swap C.reg_p C.reg_L) le fun a ha => ?_)
  rw [sup_right_comm, sup_assoc]
  exact GP.ann.1 (C.kills (C.y_ann (by rw [sup_right_comm]; exact mem_sup_left ha)) GP.mem)

theorem top (t : IsTop X ⊥ (j - g) 𝔞) :
    𝔞 ⊔ ParameterIdeal u = 𝔯 ⊔ span {L false} ∧ ∃ x, (∀ a, u a * x ∈ 𝔞) ∧ x - q * L' ∈ 𝔯 ⊔ span {L false} := by
  obtain ⟨z, G⟩ := exists_gen t
  obtain ⟨w, hw, c, -, e, hc⟩ := C.beta_gen d hq G
  obtain ⟨b', hb', B⟩ := C.point
  obtain ⟨b, hb, f⟩ := lift_cyc C.hyp.units (C.hyp.cut.ffB _) (C.ends_above _) (.inl rfl) hb'
  obtain ⟨x, hx⟩ := G.gen (hom_cyc Φ.proj (hom_cyc (Φ.incl true) hb))
  refine ⟨C.sup_parameterIdeal_eq_sup_span d hq G, x * c, fun a => ?_, ?_⟩
  · rw [← mul_assoc]
    refine mul_mem_right _ _ (G.ann.1 ?_)
    rw [mul_smul, ← hx, smul_cl_eq_zero]
    simpa using hom_apply_mem_boundaries₃ Φ.proj (hom_apply_mem_boundaries₃ (Φ.incl true) ((C.laws.units a).map_cyc hb (j - g)))
  · have := C.beta_rel le_rfl C.genI B (.intro hw e hc) ((hom_cl_congr _ (hom_cl_congr _ f)).trans (cl_smul_mono bot_le hx))
    exact mem_of_eq (sub_mem (add_mem (mem_sup_left hq) self_mem) this)

theorem value {f : Φ.FrameOperator} (hf : f.IsBdry u g) {a b : A} (ha : HasVal (ParameterIdeal u) j f.onE a) (hb : HasVal ⊥ (j - g) f.onX b) :
    b - a ∈ 𝔯 ⊔ span {L false} := by
  obtain ⟨a₀, ne, un⟩ := d.unit
  obtain ⟨𝔞, t, -⟩ := (C.exterior d hq).first C.hyp.units C.hyp.cut.ffX ne un
  obtain ⟨z, G⟩ := exists_gen t
  obtain ⟨w, hw, c, un, e, hc⟩ := C.beta_gen d hq G
  have GI := G.top C.hyp.units C.hyp.cut.ffX C.above (.inl rfl)
  rw [C.sup_parameterIdeal_eq_sup_span d hq G] at GI
  obtain ⟨x, hx, ex⟩ := (C.exact (Submodule.smul_mem _ (L false) hw)).1 (by rw [map_smul, map_smul, ← e, GI.ann.2 self_mem])
  rw [map_smul] at ex
  have Θ := C.laws.Theta_isChainMap
  have i1 : cl (ParameterIdeal u) ((Φ.incl false).f _ ((f.onB false).f _ x)) = L false • cl (ParameterIdeal u) (f.onW.f _ w) := by
    rw [← hom_cl_smul _ ex]; simpa using Null.square hf.incl hx (j - g)
  have key : cl (ParameterIdeal u) (Φ.Θ _ j (f.onW.f _ w)) = cl (ParameterIdeal u) (a • Φ.Θ _ j w) := by
    refine C.genI.cancel (reg_of_sup C.hyp.units.p_mem C.reg_p C.reg_L) (Θ.map_cyc (hom_cyc _ hw) j)
      (Submodule.smul_mem _ _ (Θ.map_cyc hw j)) ?_
    rw [← Θ.cl_smul i1 j, C.Θ_incl le_rfl C.genI (hom_cyc _ hx), Null.square hf.aug hx j,
      cl_eq_smul.2 (ha _ ((C.laws.augmentation_compatibility _).map_cyc hx j)), smul_comm, ← C.Θ_incl le_rfl C.genI hx, Θ.cl_smul ex j, map_smul, smul_comm]
  rw [map_smul, hc, smul_smul] at key
  have B : Beta Φ v (L false) (ParameterIdeal u) (f.onX.f _ z) (a * c) :=
    .intro (hom_cyc f.onW hw) (by rw [hom_cl_congr _ e]; simpa using (Null.square hf.proj hw (j - g)).symm) key
  exact (mul_unit_mem_iff_mem _ un).1 (mem_of_eq (neg_mem
    (C.beta_rel le_rfl C.genI B (.intro hw e hc) (cl_smul_mono bot_le (cl_eq_smul.2 (hb z G.mem))))))
end Ctx
end ArtinAllFields.CyclicPatchedModules.ExteriorSigns
