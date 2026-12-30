import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.PureTensors
import Gln.ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
noncomputable section
set_option linter.unusedSectionVars false
open Function
open scoped Classical Pointwise
namespace ArtinAllFields.Top.StageAnnihilator
open Loc
variable {Λ n : Type} [CommRing Λ] [Fintype n] [DecidableEq n] [LinearOrder n]
section
variable {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] {U : Subgroup Fˣ}

variable (n) in
def borel₂ (U : Subgroup Fˣ) : Set (GL n F) := {h | (∀ i j, j < i → h.val i j = 0) ∧ ∃ t : n → Fˣ, ∀ i, h.val i i = t i ∧ t i ∈ U}

theorem mem_borel_of_mem_unipotent {h : GL n F} (H : h ∈ unip n F) : h ∈ borel₂ n U := ⟨H.1, 1, fun i => ⟨H.2 i, one_mem _⟩⟩

theorem exists_unipotent_mul_diag_of_mem_borel {h : GL n F} (H : h ∈ borel₂ n U) : ∃ m ∈ unip n F, ∃ t : n → Fˣ, (∀ i, t i ∈ U) ∧ h = m * Loc.diag t := by
  obtain ⟨a, t, b⟩ := H
  refine ⟨h * Loc.diag t⁻¹, ⟨fun i j l => ?_, fun i => ?_⟩, t, fun i => (b i).2, by simp⟩ <;> rw [IwahoriSchwartzHecke.mul_diag_apply]
  · rw [a i j l, zero_mul]
  · simp [(b i).1]

theorem isModel_integ (hU : IsDeep Λ U) : IsModel (borel₂ n U) (integ Λ U) := by
  refine ⟨mem_borel_of_mem_unipotent IwahoriSchwartzHecke.unip_one, integ_injective hU, fun f => ?_, fun φ h => IwahoriSchwartzHecke.integ_surj hU ?_⟩
  · obtain ⟨a, b, c, C, hC, d⟩ := IwahoriSchwartzHecke.integ_mem hU.1 f
    refine ⟨a, fun h H g => ?_, C, hC, fun g hg => ?_⟩
    · obtain ⟨m, hm, t, ht, rfl⟩ := exists_unipotent_mul_diag_of_mem_borel H
      rw [← mul_assoc, c _ _ ht, b _ _ hm]
    · obtain ⟨x, hx, m, hm, rfl⟩ := d hg
      exact ⟨m⁻¹, mem_borel_of_mem_unipotent (IwahoriSchwartzHecke.unip_inv hm), by simpa⟩
  · obtain ⟨a, b, C, hC, d⟩ := h
    refine ⟨a, fun g m hm => b _ (mem_borel_of_mem_unipotent hm) _, fun g t ht => b _ ⟨fun i j l => ?_, t, fun i => ⟨?_, ht i⟩⟩ _, _,
      hC.mul (IwahoriSchwartzHecke.isCompact_iwahori₆ hU.1), fun g hg => ?_⟩
    · simp [IwahoriSchwartzHecke.diag_val, l.ne']
    · simp [IwahoriSchwartzHecke.diag_val]
    · obtain ⟨h, H, e⟩ := d g hg
      obtain ⟨m, hm, t, ht, rfl⟩ := exists_unipotent_mul_diag_of_mem_borel H
      exact ⟨_, ⟨_, e, _, (iwahoriSubgroupWithDiagonal n U).inv_mem (IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame hU.1 ht), rfl⟩, _, IwahoriSchwartzHecke.unip_inv hm, by group⟩

variable (Λ n F) in
def sph : (GL n F ⧸ maxCompact n F →₀ Λ) →ₗ[Λ] GL n F → Λ := LinearMap.pi fun g => Finsupp.lapply (g : GL n F ⧸ maxCompact n F)

theorem sph_smul (x g : GL n F) (f : GL n F ⧸ maxCompact n F →₀ Λ) : sph Λ n F (f.mapDomain (x • ·)) g = sph Λ n F f (x⁻¹ * g) := by
  simpa [sph] using ApartmentLocalization.mapDomain_apply x f (x⁻¹ * g : GL n F)

theorem isModel_sph (hU : IsTame U) : IsModel (maxCompact n F : Set (GL n F)) (sph Λ n F) := by
  have := QuotientGroup.discreteTopology (Subgroup.isOpen_mono (iwahori_le_maxCompact (ι := n) hU) (isOpen_iwahori₈ hU))
  refine ⟨(maxCompact n F).one_mem, fun f g h => Finsupp.ext (QuotientGroup.mk_surjective.forall.2 (congrFun h)), fun f => ?_, ?_⟩
  · refine ⟨(IsLocallyConstant.of_discrete f).comp_continuous QuotientGroup.continuous_mk,
      fun h H g => congrArg f (QuotientGroup.mk_mul_of_mem g H), _, (f.support.finite_toSet.image Quotient.out).isCompact, fun g hg => ?_⟩
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (maxCompact n F) g
    exact ⟨h, h.2, QuotientGroup.mk g, Finsupp.mem_support_iff.2 hg, e⟩
  · rintro φ ⟨-, b, C, hC, d⟩
    refine ⟨.ofSupportFinite (fun x => φ x.out) ((hC.image (QuotientGroup.continuous_mk (N := maxCompact n F))).finite_of_discrete.subset
      fun x hx => ?_), funext fun g => ?_⟩
    · obtain ⟨h, H, m⟩ := d _ hx
      exact ⟨_, m, (QuotientGroup.mk_mul_of_mem _ H).trans x.out_eq⟩
    · obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (maxCompact n F) g
      exact (congrArg φ e).trans (b _ h.2 g)

theorem le_units (hU : IsTame U) : U ≤ units F := fun u h => IwahoriGroup₂.mem_units.2 (hU.norm_eq u h)

theorem deep_units (hU : IsDeep Λ U) : IsDeep Λ (units F) := by
  obtain ⟨m, a, b, ζ, c, d⟩ := hU.root
  exact ⟨⟨hU.nontrivial, fun _ => IwahoriGroup₂.mem_units.1, fun u h => le_units hU.1 (hU.mem u h)⟩, m, a, b, ζ, le_units hU.1 c, d⟩

theorem integ_pull (hU : IsDeep Λ U) (f) : integ Λ U (hk Λ (iwahoriSubgroupWithDiagonal n (units F)) (iwahoriSubgroupWithDiagonal n U) 1 f) = integ Λ (units F) f :=
  LinearMap.congr_fun (integral_comp_hecke_one (deep_units hU).1 hU.1 (le_units hU.1)) f

theorem up_split (hU : IsDeep Λ U) : ∃ r : (GL n F ⧸ iwahoriSubgroupWithDiagonal n U →₀ Λ) →ₗ[Λ] GL n F ⧸ maxCompact n F →₀ Λ,
    ∀ f, r (hk Λ (iwahoriSubgroupWithDiagonal n (units F)) (iwahoriSubgroupWithDiagonal n U) 1 (up Λ (units F) f)) = f := by
  have : hk Λ (iwahoriSubgroupWithDiagonal n (units F)) (iwahoriSubgroupWithDiagonal n U) 1 ∘ₗ up Λ (units F) = up Λ U := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (integ_injective hU (funext fun g => ?_))
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, integ_pull hU, integ_up hU.1, integ_up (deep_units hU).1]
  refine ⟨Finsupp.lcomapDomain (fun x : GL n F ⧸ maxCompact n F => (x.out : GL n F ⧸ iwahoriSubgroupWithDiagonal n U)) fun x y h => ?_, fun f => ?_⟩
  · simpa using QuotientGroup.eq.2 (iwahori_le_maxCompact hU.1 (QuotientGroup.eq.1 h))
  · rw [← LinearMap.comp_apply (hk _ _ _ _), this]
    exact Finsupp.ext fun x => (up_apply hU.1 f x.out).trans (congrArg f x.out_eq)

theorem down_split (hU : IsTame U) : ∃ s : (GL n F ⧸ maxCompact n F →₀ Λ) →ₗ[Λ] GL n F ⧸ iwahoriSubgroupWithDiagonal n U →₀ Λ, ∀ f, down Λ U (s f) = f := by
  refine ⟨Finsupp.lmapDomain Λ Λ fun x => (x.out : GL n F ⧸ iwahoriSubgroupWithDiagonal n U), fun f => ?_⟩
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b c d => rw [map_add, map_add, c, d]
  | single a b => simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, down_single hU, QuotientGroup.out_eq']
end

variable {J G V V' V₀ : Type} [Fintype J] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F : J → Type} [∀ j, NormedField (F j)]
  [∀ j, IsUltrametricDist (F j)] [∀ j, ProperSpace (F j)] {U : ∀ j, Subgroup (F j)ˣ} {D : Factors G fun j => GL n (F j)} {O : Set (G → Λ)}
  [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [AddCommGroup V₀] [Module Λ V₀]
  {ι : V →ₗ[Λ] G → Λ} {inc : V' →ₗ[Λ] V} {ι₀ : V₀ →ₗ[Λ] G → Λ}
namespace IsTens
variable (h : IsTens D (fun j => integ Λ (U j)) O ι) (hU : ∀ j, IsDeep Λ (U j))

def act : Representation Λ (J → Equiv.Perm n) V where
  toFun w := h.map h fun j => weyl Λ (U j) (w j)
  map_one' := LinearMap.ext (h.map_id fun _ => LinearMap.congr_fun weyl_one)
  map_mul' a b := LinearMap.ext fun v => by
    rw [Module.End.mul_apply, map_map]
    simp only [Pi.mul_apply, weyl_mul (hU _)]; rfl

theorem act_left (w : J → Equiv.Perm n) {T : V →ₗ[Λ] V} (x : G) (hT : ∀ v g, ι (T v) g = ι v (x⁻¹ * g)) (v : V) :
    h.act hU w (T v) = T (h.act hU w v) :=
  h.map_left h (fun j => weyl Λ (U j) (w j))
    (fun j x φ => ⟨φ.mapDomain (x • ·), fun g => integ_smul x g φ, fun g => by rw [weyl, hecke_mapDomain_smul, integ_smul]⟩) x hT hT v

theorem down_left (h₀ : IsTens D (fun j => sph Λ n (F j)) O ι₀) {T : V →ₗ[Λ] V} {T' : V₀ →ₗ[Λ] V₀} (x : G)
    (hT : ∀ v g, ι (T v) g = ι v (x⁻¹ * g)) (hT' : ∀ v g, ι₀ (T' v) g = ι₀ v (x⁻¹ * g)) (v : V) :
    h.map h₀ (fun j => down Λ (U j)) (T v) = T' (h.map h₀ (fun j => down Λ (U j)) v) :=
  h.map_left h₀ _ (fun j x φ => ⟨φ.mapDomain (x • ·), fun g => integ_smul x g φ, fun g => by rw [down, hecke_mapDomain_smul, sph_smul]⟩) x hT hT' v

theorem act_tor (w : J → Equiv.Perm n) (t : ∀ j, n → (F j)ˣ) {x x' : G} (hx : ∀ j, D.cmp x j = Loc.diag (t j ∘ w j))
    (hx' : ∀ j, D.cmp x' j = Loc.diag (t j)) (e : D.off x' = D.off x) (c : Λ) {T T' : V →ₗ[Λ] V}
    (hT : ∀ v g, ι (T v) g = c * ι v (g * x⁻¹)) (hT' : ∀ v g, ι (T' v) g = c * ι v (g * x'⁻¹)) (v : V) :
    h.act hU w (T v) = T' (h.act hU w v) := by
  refine h.map_comm h _ (fun φ A => ⟨fun j => tor Λ (U j) (t j ∘ w j) (φ j), fun g => c * A (g * (D.off x)⁻¹),
    fun v hv => funext fun g => ?_, fun v hv => funext fun g => ?_⟩) v
  · simp only [hT, hv, Factors.pure, integ_tor (hU _), map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hx]; ring
  · have this (j) : weyl Λ (U j) (w j) (tor Λ (U j) (t j ∘ w j) (φ j)) = tor Λ (U j) (t j) (weyl Λ (U j) (w j) (φ j)) := by
      rw [← Module.End.mul_apply, ← tor_mul_weyl (hU j), Module.End.mul_apply]
    simp only [hT', hv, Factors.pure, this, integ_tor (hU _), map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hx', e]; ring

include h hU in
theorem invariants (good : ∀ v, Good D (fun j => borel₂ n (U j)) O (ι v)) (inj : Injective inc)
    (mem : ∀ v, (∃ x, inc x = v) ↔ ∀ t : ∀ j, n → (F j)ˣ, (∀ j i, t j i ∈ units (F j)) → ∀ g, ι v (g * D.loc fun j => Loc.diag (t j)) = ι v g) :
    IsTens D (fun j => integ Λ (units (F j))) O (ι ∘ₗ inc) := by
  refine .of_good (fun j => isModel_integ (deep_units (hU j))) (h.inj.comp inj) (fun A hA φ => ?_) fun v => ?_
  · obtain ⟨v, hv⟩ := h.mem A hA fun j => hk Λ _ _ 1 (φ j)
    simp only [integ_pull (hU _)] at hv
    obtain ⟨x, rfl⟩ := (mem v).2 fun t ht g => by
      have this (j g) := (IwahoriSchwartzHecke.integ_mem (deep_units (hU j)).1 (φ j)).2.2.1 g (t j) (ht j)
      simp [hv, Factors.pure, this]
    exact ⟨x, hv⟩
  · obtain ⟨a, b, c, d⟩ := good (inc v)
    refine ⟨a, fun y hy g => ?_, fun j => ?_, d⟩
    · choose m hm t ht e using fun j => exists_unipotent_mul_diag_of_mem_borel (hy j)
      rw [show y = m * fun j => Loc.diag (t j) from funext e, map_mul, ← mul_assoc]
      exact ((mem _).1 ⟨v, rfl⟩ t ht _).trans (b m (fun j => mem_borel_of_mem_unipotent (hm j)) g)
    · obtain ⟨C, hC, c⟩ := c j
      refine ⟨C, hC, fun g hg => ?_⟩
      obtain ⟨x, ⟨p, t, q⟩, m⟩ := c g hg
      exact ⟨x, ⟨p, t, fun i => ⟨(q i).1, le_units (hU j).1 (q i).2⟩⟩, m⟩

theorem down_facts (two : IsUnit (2 : Λ)) (h' : IsTens D (fun j => integ Λ (units (F j))) O (ι ∘ₗ inc)) (h₀ : IsTens D (fun j => sph Λ n (F j)) O ι₀) :
    Surjective (h'.map h₀ fun j => down Λ (units (F j))) ∧
    (∀ v, h'.map h₀ (fun j => down Λ (units (F j))) v = 0 → ∀ P : Submodule Λ V, (∀ w x, h.act hU w (inc x) - inc x ∈ P) → inc v ∈ P) ∧
    ∃ u : V₀ →ₗ[Λ] V, (∃ r : V →ₗ[Λ] V₀, ∀ x, r (u x) = x) ∧
      ∀ v, u (h'.map h₀ (fun j => down Λ (units (F j))) v) = ∑ w, h.act hU w (inc v) := by
  have hU' j := deep_units (hU j)
  have e (x) : inc x = h'.map h (fun j => hk Λ _ _ 1) x := h'.ext (fun v φ A hv => h.inj (by
    rw [h'.map_pure h _ hv]; simp only [integ_pull (hU _)]; exact hv)) x
  have ac (w x) : h.act hU w (inc x) = inc (h'.map h' (fun j => weyl Λ _ (w j)) x) := by
    change h.map h _ _ = _
    rw [e, e, map_map, map_map]
    simp only [weyl_comp_hecke_one (hU' _) (hU _) (.inl (le_units (hU _).1))]
  choose s hs using fun j => down_split (Λ := Λ) (n := n) (hU' j).1
  choose r hr using fun j => up_split (n := n) (hU j)
  refine ⟨fun x => ⟨h₀.map h' s x, by rw [map_map]; exact h₀.map_id hs x⟩, fun v hv P hP => ?_,
    inc ∘ₗ h₀.map h' fun j => up Λ _, ⟨h.map h₀ r, fun x => ?_⟩, fun v => ?_⟩
  · have := h'.apply_map (P.mkQ ∘ₗ inc) (fun j w => weyl Λ (units (F j)) w) (fun _ => weyl_one) (fun w x => by
      simp only [LinearMap.comp_apply, ← ac]; exact (Submodule.Quotient.eq _).2 (hP w x)) (fun j => s j ∘ₗ down Λ _)
      (fun j x => by rw [← ker_down (hU' j) two]; simp [hs]) v
    rw [← h'.map_map h₀ h', hv, map_zero, map_zero] at this
    exact (Submodule.Quotient.mk_eq_zero _).1 this.symm
  · rw [LinearMap.comp_apply, e, map_map, map_map]; exact h₀.map_id hr x
  · rw [LinearMap.comp_apply, map_map]
    simp only [up_down (hU' _), ac]
    rw [h'.map_sum', _root_.map_sum]
end IsTens
end ArtinAllFields.Top.StageAnnihilator
