import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

private theorem P1LexD_cpt (hc : ProfiniteClosureFacts) (P : Type) [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    [T2Space P] (hz : Subgroup.center P = ⊥) (V : Set P) (hV : IsOpen V) (h1 : (1 : P) ∈ V) :
    ∃ U : OpenNormalSubgroup P, ∀ x : P, (∀ y, (x * y * x⁻¹)⁻¹ * y ∈ U) → x ∈ V := by
  have : Nonempty (OpenNormalSubgroup P) :=
    ⟨{ toOpenSubgroup := ⊤, isNormal' := Subgroup.normal_top }⟩
  obtain ⟨U, hU⟩ := hV.isClosed_compl.isCompact.elim_directed_family_closed
    (fun U : OpenNormalSubgroup P => {x : P | ∀ y, (x * y * x⁻¹)⁻¹ * y ∈ U})
    (fun U => by
      rw [Set.setOf_forall]
      refine isClosed_iInter fun y => ?_
      exact U.toOpenSubgroup.isClosed.preimage
        (f := fun x : P => (x * y * x⁻¹)⁻¹ * y) (by fun_prop))
    (by
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hx, hx'⟩
      rw [Set.mem_iInter] at hx'
      have : x ∈ Subgroup.center P := by
        rw [Subgroup.mem_center_iff]
        intro y
        have h := ((hc P P).2.2.2.1 {x * y * x⁻¹} y).2 fun N => ⟨_, rfl, hx' N y⟩
        rw [closure_singleton, Set.mem_singleton_iff] at h
        exact (mul_inv_eq_iff_eq_mul.1 h.symm).symm
      rw [hz, Subgroup.mem_bot] at this
      exact hx (this ▸ h1))
    (fun U W => ⟨U ⊓ W, fun x hx y => (inf_le_left : U ⊓ W ≤ U) (hx y),
      fun x hx y => (inf_le_right : U ⊓ W ≤ W) (hx y)⟩)
  refine ⟨U, fun x hx => ?_⟩
  by_contra h
  exact (Set.eq_empty_iff_forall_notMem.1 hU.inter_eq) x ⟨h, hx⟩

private theorem P1LexD_act (K G : Type) [Group K] [Group G] (f : K →* G)
    (hf : Function.Injective f) (hn : f.range.Normal) (L : Subgroup K) [L.FiniteIndex] [L.Normal]
    (hL : ∀ φ : K →* K, L.map φ ≤ L) :
    ∃ M : Subgroup G, M.FiniteIndex ∧ ∀ k, f k ∈ M → ∀ y, (k * y * k⁻¹)⁻¹ * y ∈ L := by
  have h : ∀ g y, ∃ z, f z = g * f y * g⁻¹ := fun g y => hn.conj_mem _ ⟨y, rfl⟩ g
  choose c hc using h
  let φ : G → K →* K := fun g => MonoidHom.mk' (c g) fun a b => hf (by
    simp only [map_mul, hc]; group)
  have hφ : ∀ g, L ≤ L.comap (φ g) := fun g => Subgroup.map_le_iff_le_comap.1 (hL _)
  let A : MulAction G (K ⧸ L) :=
    { smul := fun g q => QuotientGroup.map L L (φ g) (hφ g) q
      one_smul := by
        rintro ⟨y⟩
        change ((c 1 y : K) : K ⧸ L) = (y : K ⧸ L)
        congr 1
        exact hf (by simp [hc])
      mul_smul := by
        rintro a b ⟨y⟩
        change ((c (a * b) y : K) : K ⧸ L) = ((c a (c b y) : K) : K ⧸ L)
        congr 1
        exact hf (by simp only [hc]; group) }
  refine ⟨(MulAction.toPermHom G (K ⧸ L)).ker, inferInstance, fun k hk y => ?_⟩
  have h1 : ((c (f k) y : K) : K ⧸ L) = (y : K ⧸ L) :=
    congrArg (fun e : Equiv.Perm (K ⧸ L) => e (y : K ⧸ L)) (MonoidHom.mem_ker.1 hk)
  have h2 : c (f k) y = k * y * k⁻¹ := hf (by simp [hc])
  rw [h2] at h1
  exact QuotientGroup.eq.1 h1

theorem inducesProfiniteTopology_of_center_eq_bot (hs : CofinalInvariantSequence) (he : ProfiniteExtensionStatement) (hc : ProfiniteClosureFacts) (ho : FiniteIndexOpenSubgroups) :
    ∀ (K G : Type) [Group K] [Group G] (f : K →* G),
    Function.Injective f → Group.FG K → f.range.Normal →
    Subgroup.center (Hat K) = ⊥ → InducesProfiniteTopology K G f := by
  intro K G _ _ f hf hfg hn hz H _ hH
  obtain ⟨hop, hcm, -⟩ := (ho K).1 H hH
  obtain ⟨U, hU⟩ := P1LexD_cpt hc (Hat K) hz _ hop (Subgroup.one_mem _)
  obtain ⟨Hn, h1, h2, h3⟩ := hs K hfg
  obtain ⟨n, hle⟩ := h3 _ ((ho K).2 U.toSubgroup U.toOpenSubgroup.isOpen).1
  obtain ⟨_, _⟩ := h1 n
  obtain ⟨M, hM, hk⟩ := P1LexD_act K G f hf hn (Hn n) fun φ => h2 φ n
  refine ⟨M, hM, fun k hkM => ?_⟩
  rw [← hcm]
  refine hU (Hat.of k) fun y => ?_
  refine Hat.dense.induction_on (p := fun y => (Hat.of k * y * (Hat.of k)⁻¹)⁻¹ * y ∈ U) y ?_ ?_
  · exact U.toOpenSubgroup.isClosed.preimage
      (f := fun y : Hat K => (Hat.of k * y * (Hat.of k)⁻¹)⁻¹ * y) (by fun_prop)
  · intro a
    have := Subgroup.mem_comap.1 (hle (hk k hkM a))
    simp only [map_mul, map_inv] at this
    exact this

end P1
end PadicSections.GrothendieckTeichmullerTheory
