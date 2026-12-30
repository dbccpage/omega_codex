import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeRhamCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.SheetPushforward
section
variable {X A C : Type} [TopologicalSpace X] [AddCommGroup A] {𝒞 : Cx X A} {Z Z' U U' : Set X} {k : ℤ} {a b : A}

theorem openIn_le : OpenIn U Z → U ⊆ Z := fun ⟨_, _, e⟩ => e ▸ Set.inter_subset_left
theorem openIn_trans : OpenIn U Z → OpenIn Z Z' → OpenIn U Z' := fun ⟨_, o, e⟩ ⟨_, o', e'⟩ => ⟨_, o'.inter o, by rw [e, e', Set.inter_assoc]⟩
theorem openIn_inter (h : OpenIn U Z) (T) : OpenIn (U ∩ T) (Z ∩ T) := let ⟨_, o, e⟩ := h; ⟨_, o, by rw [e, Set.inter_right_comm]⟩
theorem openIn_between (h : OpenIn U Z) (l : U ⊆ Z') (l' : Z' ⊆ Z) : OpenIn U Z' := by
  obtain ⟨O, o, rfl⟩ := h
  exact ⟨O, o, Set.ext fun x => ⟨fun h => ⟨l h, h.2⟩, fun h => ⟨l' h.1, h.2⟩⟩⟩
theorem closedIn_diff : OpenIn U Z → ClosedIn (Z \ U) Z := fun ⟨_, o, e⟩ => ⟨_, o.isClosed_compl, by rw [e]; ext; simp⟩

theorem exact_congr (h : 𝒞.Exact Z k a) (d : b ∈ 𝒞.deg k) (e : 𝒞.NullOn Z (b - a)) : 𝒞.Exact Z k b :=
  let ⟨c, hc, n⟩ := h.prim; ⟨d, c, hc, fun x m => by simpa using add_mem (e x m) (n x m)⟩

variable (s : 𝒞.IsSoft) [T3Space X]
include s

theorem closed_open (o : OpenIn U Z) (h : 𝒞.Closed Z k a) (n : 𝒞.NullOn (Z \ U) a) : 𝒞.Closed U k a :=
  ⟨s.chain_open o h.1 n, fun x m => h.closed x (openIn_le o m)⟩

theorem exists_closed (o : OpenIn U Z) (h : 𝒞.Closed U k a) : ∃ b, 𝒞.Closed Z k b ∧ 𝒞.NullOn U (a - b) ∧ 𝒞.NullOn (Z \ U) b :=
  let ⟨b, c, e, n⟩ := s.exists_extend o h.1
  ⟨b, s.closed_extend (openIn_le o) ⟨c, fun x m => by simpa using sub_mem (h.closed x m) (s.d_null x _ (e x m))⟩ n, e, n⟩

variable {c : X → C} (o : ∀ i, OpenIn (Z ∩ c ⁻¹' {i}) Z)
include o

theorem glue (h : 𝒞.Chain Z k a) {l : ℤ} {b : C → A} (hb : ∀ i, 𝒞.Chain (Z ∩ c ⁻¹' {i}) l (b i)) :
    ∃ g, 𝒞.Chain Z l g ∧ ∀ x ∈ Z, g - b (c x) ∈ 𝒞.null x ∨ (g ∈ 𝒞.null x ∧ a ∈ 𝒞.null x) := by
  classical
  choose g hg e n using fun i => s.exists_extend (o i) (hb i)
  choose O op eq using o
  obtain ⟨K, le, cK, z⟩ := h.supp
  obtain ⟨t, ht⟩ := cK.elim_finite_subcover O op fun x m => Set.mem_iUnion.2 ⟨_, ((eq (c x)).subset ⟨le m, rfl⟩).2⟩
  choose L lL cL zL using fun i => (hg i).supp
  refine ⟨∑ i ∈ t, g i, ⟨sum_mem fun i _ => (hg i).deg, fun x m => sum_mem fun i _ => by_cases ((hg i).reg x) fun k => s.le x (n i x ⟨m, k⟩),
    _, Set.iUnion₂_subset fun i _ x m => (lL i m).1, t.isCompact_biUnion fun i _ => cL i, fun x m => sum_mem fun i hi =>
      by_cases (fun k => zL i x ⟨k, fun k => m.2 (Set.mem_biUnion hi k)⟩) fun k => n i x ⟨m.1, k⟩⟩, fun x m => ?_⟩
  by_cases k : c x ∈ t
  · left
    rw [← Finset.sum_erase_add _ _ k, ← sub_sub_eq_add_sub]
    exact sub_mem (sum_mem fun i hi => n i x ⟨m, fun k => Finset.ne_of_mem_erase hi k.2.symm⟩) (e _ x ⟨m, rfl⟩)
  · have (i) (hi : i ∈ t) : x ∉ Z ∩ c ⁻¹' {i} := fun h => k ((show c x = i from h.2) ▸ hi)
    refine .inr ⟨sum_mem fun i hi => n i x ⟨m, this i hi⟩, z x ⟨m, fun h => ?_⟩⟩
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (ht h)
    exact this i hi (eq i ▸ ⟨m, h⟩)

theorem exact_of_pieces (h : 𝒞.Closed Z k a) (e : ∀ i, 𝒞.Exact (Z ∩ c ⁻¹' {i}) k a) : 𝒞.Exact Z k a := by
  choose b hb n using fun i => (e i).prim
  obtain ⟨g, hg, H⟩ := glue s o h.1 hb
  exact ⟨h.deg, g, hg, fun x m => (H x m).elim (fun h => by simpa using sub_mem (n _ x ⟨m, rfl⟩) (s.d_null x _ h))
    fun h => sub_mem h.2 (s.d_null x _ h.1)⟩
end

variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k l : ℤ} {β : AlexanderSpanierDeRhamCochain p R} {e : AlexanderSpanierDeRhamCochain p S}

theorem exists_twist {C : Type} {c : Pt p R → C} (o : ∀ i, OpenIn (Z ∩ c ⁻¹' {i}) Z) (cl : ∀ i, ClosedIn (Z ∩ c ⁻¹' {i}) Z)
    (h : deRhamComplex.Closed Z k β) (a : C → ℂ_[p]) : ∃ ψ, deRhamComplex.Closed Z k ψ ∧ ∀ x ∈ Z, ψ - a (c x) • β ∈ deRhamComplex.null x := by
  obtain ⟨g, hg, H⟩ := glue isSoft_deRham o h.1 fun i => ((h.smul (a i)).restrict (cl i)).1
  have (x) (m : x ∈ Z) : g - a (c x) • β ∈ deRhamComplex.null x := (H x m).elim id fun h => sub_mem h.1 (AlexanderSpanierDeRhamCochain.null_smul h.2 _)
  exact ⟨g, ⟨hg, fun x m => by simpa using add_mem (isSoft_deRham.d_null x _ (this x m)) ((h.smul (a (c x))).closed x m)⟩, this⟩

variable (f)
theorem deg_map (h : β ∈ deRhamComplex.deg k) : AlexanderSpanierDeRhamCochain.map f β ∈ deRhamComplex.deg k :=
  (Cx.Cocycle.map (Z := ∅) (Z' := ∅) ⟨h, nofun, nofun⟩ nofun).deg

theorem chain_mul (h : deRhamComplex.Chain Z k β) (h' : deRhamComplex.Chain Z' l e) : deRhamComplex.Chain (above f Z' Z) (k + l) (AlexanderSpanierDeRhamCochain.map f β * e) :=
  let ⟨_, a, c, n⟩ := h.supp; let ⟨_, a', c', n'⟩ := h'.supp
  ⟨AlexanderSpanierDeRhamCochain.deg_mul (deg_map f h.deg) h'.deg, fun x m => AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_map (h.reg _ m.2)) (h'.reg x m.1), _,
    Set.inter_subset_inter a' (Set.preimage_mono a), c'.inter_right (c.isClosed.preimage (Pt.continuous_comap f)), fun x m =>
      (not_and_or.1 m.2).elim (fun k => AlexanderSpanierDeRhamCochain.mul_null _ (n' x ⟨m.1.1, k⟩)) fun k => AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_map (n _ ⟨m.1.2, k⟩)) _⟩

theorem d_mul (h : β ∈ deRhamComplex.deg k) (e) : deRhamComplex.d (AlexanderSpanierDeRhamCochain.map f β * e) = AlexanderSpanierDeRhamCochain.map f (deRhamComplex.d β) * e + (-1 : ℂ_[p]) ^ k • (AlexanderSpanierDeRhamCochain.map f β * deRhamComplex.d e) :=
  (AlexanderSpanierDeRhamCochain.D_mul (deg_map f h) e).trans (by rw [AlexanderSpanierDeRhamCochain.D_map]; rfl)

theorem closed_mul (h : deRhamComplex.Closed Z k β) (h' : deRhamComplex.Closed Z' l e) : deRhamComplex.Closed (above f Z' Z) (k + l) (AlexanderSpanierDeRhamCochain.map f β * e) :=
  ⟨chain_mul f h.1 h'.1, fun x m => by
    rw [d_mul f h.deg]
    exact add_mem (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_map (h.closed _ m.2)) _) (AlexanderSpanierDeRhamCochain.null_smul (AlexanderSpanierDeRhamCochain.mul_null _ (h'.closed x m.1)) _)⟩

theorem exact_mul (h : deRhamComplex.Exact Z k β) (h' : deRhamComplex.Closed Z' l e) : deRhamComplex.Exact (above f Z' Z) (k + l) (AlexanderSpanierDeRhamCochain.map f β * e) := by
  obtain ⟨b, hb, n⟩ := h.prim
  refine ⟨AlexanderSpanierDeRhamCochain.deg_mul (deg_map f h.deg) h'.deg, _, sub_add_eq_add_sub k 1 l ▸ chain_mul f hb h'.1, fun x m => ?_⟩
  rw [d_mul f hb.deg, ← sub_sub, ← sub_mul, ← map_sub]
  exact sub_mem (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_map (n _ m.2)) _) (AlexanderSpanierDeRhamCochain.null_smul (AlexanderSpanierDeRhamCochain.mul_null _ (h'.closed x m.1)) _)

theorem mul_exact (h : deRhamComplex.Closed Z k β) (h' : deRhamComplex.Exact Z' l e) : deRhamComplex.Exact (above f Z' Z) (k + l) (AlexanderSpanierDeRhamCochain.map f β * e) := by
  obtain ⟨b, hb, n⟩ := h'.prim
  have g := h.smul ((-1) ^ k)⁻¹
  refine ⟨AlexanderSpanierDeRhamCochain.deg_mul (deg_map f h.deg) h'.deg, _, add_sub k l 1 ▸ chain_mul f g.1 hb, fun x m => ?_⟩
  rw [d_mul f g.deg, map_smul (AlexanderSpanierDeRhamCochain.map f), smul_mul_assoc, smul_inv_smul₀ (zpow_ne_zero _ (by simp)), sub_add_eq_sub_sub_swap, ← mul_sub]
  exact sub_mem (AlexanderSpanierDeRhamCochain.mul_null _ (n x m.1)) (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_map (g.closed _ m.2)) _)

variable {f} {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ] {ρ : Γ →* S →ₐ[ℂ_[p]] S}

theorem isCover_sheet (h : IsCover ρ f Z' Z) {Γ₀ : Subgroup Γ} (cl : IsClosed (Γ₀ : Set Γ)) {U T} (hU : IsSheet ρ Γ₀ Z' U) (hT : IsClosed T) :
    IsCover (ρ.comp Γ₀.subtype) f (above f U T) (Pt.comap f '' U ∩ T) := by
  have le : above f U T ⊆ Z' := fun _ m => openIn_le hU.1 m.1
  have hT' := hT.preimage (Pt.continuous_comap f)
  have fix (x : Pt p S) (γ) : x.comap (ρ γ) ∈ Pt.comap f ⁻¹' T ↔ x.comap f ∈ T := by rw [Set.mem_preimage, Pt.comap_comap, h.fix]
  refine ⟨⟨fun γ x m => ⟨(hU.2 γ x m.1).2 γ.2, (fix x γ).2 m.2⟩, fun V l c s ε e => (continuous_subtype_val.tendsto (1 : Γ₀)).eventually (h.cont V (l.trans le) c s ε e)⟩,
    (h.top.openIn hU.1).closedIn ⟨_, hT', rfl⟩, (h.base.openIn (h.openIn hU.1)).closedIn ⟨_, hT, rfl⟩, fun x m => ⟨⟨x, m.1, rfl⟩, m.2⟩,
    fun γ => h.fix γ, fun V l c => cl.isClosedEmbedding_subtypeVal.isCompact_preimage (h.proper V (l.trans le) c), fun V l c => ?_, ?_, ?_⟩
  · obtain ⟨W, a, b, d⟩ : ∃ W ⊆ U, IsCompact W ∧ V ⊆ Pt.comap f '' W := by
      refine c.induction_on (p := fun V => ∃ W ⊆ U, IsCompact W ∧ V ⊆ Pt.comap f '' W) ⟨∅, by simp⟩ (fun _ _ l ⟨W, a, b, d⟩ => ⟨W, a, b, l.trans d⟩)
        (fun _ _ ⟨W, a, b, d⟩ ⟨W', a', b', d'⟩ => ⟨_, Set.union_subset a a', b.union b', Set.image_union .. ▸ Set.union_subset_union d d'⟩) fun y m => ?_
      obtain ⟨x, hx, rfl⟩ := (l m).1
      obtain ⟨W, a, b, d⟩ := h.top.openIn hU.1 x hx
      obtain ⟨O, o, xO, d⟩ := mem_nhdsWithin.1 d
      obtain ⟨O', o', e⟩ := h.openIn (openIn_trans ⟨O, o, rfl⟩ hU.1)
      exact ⟨_, mem_nhdsWithin.2 ⟨O', o', (e.subset ⟨x, ⟨hx, xO⟩, rfl⟩).2, fun y m => e.superset ⟨openIn_le (h.openIn hU.1) (l m.2).1, m.1⟩⟩,
        W, a, b, Set.image_mono fun _ m => d m.symm⟩
    exact ⟨_, Set.inter_subset_inter_left _ a, b.inter_right hT', by rw [Set.image_inter_preimage]; exact fun y m => ⟨d m, (l m).2⟩⟩
  · rintro Ω φ ⟨⟨x, m, e⟩, t⟩
    obtain ⟨ψ, a, rfl⟩ := h.lift Ω φ (e ▸ h.maps (openIn_le hU.1 m))
    obtain ⟨γ, rfl⟩ := h.fibre a (openIn_le hU.1 m) e.symm
    exact ⟨ψ.comp (ρ γ), ⟨m, (fix (.of ψ) γ).2 t⟩, by rw [AlgHom.comp_assoc, h.fix]⟩
  · intro Ω ψ ψ' a b e
    obtain ⟨γ, rfl, u⟩ := h.orbit Ω ψ ψ' (le a) (le b) e
    exact ⟨⟨γ, (hU.2 γ _ a.1).1 b.1⟩, rfl, fun δ k => Subtype.ext (u δ k)⟩

end ArtinSoluble.L.BerkovichSpaces.SheetPushforward
