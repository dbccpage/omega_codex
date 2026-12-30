import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Spanning
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Unitary

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open IsLocalRing

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))

variable (M : Model Φ)

theorem isClosed_sub_magnus_mem (u : Module.End Λ M.complex.module)
    (V : Submodule Λ (Module.End Λ M.complex.module)) : IsClosed {c | u - M.magnus c ∈ V} := by
  have hc : Continuous fun c => ⇑(u - M.magnus c) :=
    continuous_pi fun v => continuous_const.sub (M.continuous_magnus v)
  convert (Submodule.isCompact_of_fg ((IsNoetherian.noetherian V).map
    (LinearMap.ltoFun Λ M.complex.module M.complex.module Λ))).isClosed.preimage hc using 1
  exact Set.ext fun c => ⟨fun h => ⟨u - M.magnus c, h, rfl⟩, fun ⟨x, hx, h⟩ =>
    show u - M.magnus c ∈ V from (DFunLike.coe_injective h : x = u - M.magnus c) ▸ hx⟩

theorem eventually_magnus_sub_one_mem (n : ℕ) : ∀ᶠ e in large p Φ.group, ∀ he : e ∈ torelli Φ,
    M.magnus ⟨e, he⟩ - 1 ∈ maximalIdeal Λ ^ n • (⊤ : Submodule Λ (Module.End Λ M.complex.module)) := by
  have : Finite (Λ ⧸ maximalIdeal Λ ^ n) :=
    AddSubgroup.quotient_finite_of_isOpen _ (Iwasawa.isOpen_maximalIdeal_pow p _ n)
  have := Submodule.finite_quotient_smul (maximalIdeal Λ ^ n)
    (Module.Finite.fg_top (R := Λ) (M := Module.End Λ M.complex.module))
  generalize maximalIdeal Λ ^ n • (⊤ : Submodule Λ (Module.End Λ M.complex.module)) = V at this ⊢
  have H : ∀ᶠ c in nhds 1, ∀ q, q = V.mkQ (M.magnus c) → q = V.mkQ (M.magnus 1) := by
    refine Filter.eventually_all.2 (V.mkQ_surjective.forall.2 fun u => ?_)
    simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
    by_cases hu : u - M.magnus 1 ∈ V
    · exact .of_forall fun _ _ => hu
    · exact Filter.mem_of_superset ((isClosed_sub_magnus_mem M u V).compl_mem_nhds hu) fun _ h h' => (h h').elim
  obtain ⟨s, hs, hsV⟩ := (mem_nhds_subtype _ _ _).1 H
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hs)
  filter_upwards [Large.mem_of_isOpen (p := p) (H := N.toSubgroup) N.isOpen] with e hNe he
  simpa [Submodule.Quotient.eq] using @hsV ⟨e, he⟩ (interior_subset (s := s) (hN hNe)) _ rfl

variable (h : Setting ρ Φ)
include h

theorem exists_not_dvd_trace_mul {s : Set Φ.group} (hs : s ∈ large p Φ.group) :
    ∃ c : torelli Φ, c.1 ∈ s ∧ ∃ y, ¬(p : Λ) ∣ M.complex.trace ((M.magnus c - 1) * y) := by
  by_contra! H
  obtain ⟨F⟩ := M.nonempty_genericFibre (FractionRing (First.Reduced p (Layer Φ.kernel)))
  have h₁ : F.matrix '' First.linearMaps M.action s ⊆ {1} := by
    rintro _ ⟨f, ⟨e, he, hf⟩, rfl⟩
    have hT := mem_torelli.2 (M.layerAction_eq_id_of_linear hf)
    obtain rfl : f = M.magnus ⟨e, hT⟩ := LinearMap.ext hf
    refine Burnside.eq_of_trace_mul_eq F.span_matrix fun y => ?_
    simpa only [← First.genericPoint_eq_zero (L := FractionRing (First.Reduced p (Layer Φ.kernel))),
      ← F.trace_matrix, map_mul, map_sub, map_one, sub_mul, sub_eq_zero] using H ⟨e, hT⟩ he y
  have h₄ := M.complex.four_le
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 <| Submodule.span_mono h₁ <|
    (M.span_matrix_eq_top h hs F).ge (Submodule.mem_top (x := .of fun _ _ => 1))
  have : Nontrivial (Fin (M.complex.rank - 2)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin (M.complex.rank - 2))
  simpa [hij] using congr_fun₂ ha i j

theorem exists_smul_top_le {V : Submodule Λ (Module.End Λ M.complex.module)} (hV : V.IsFullyInvariant)
    (hp : (p : Λ) • 1 ∈ V) (H : ∀ᶠ e in large p Φ.group, ∀ he : e ∈ torelli Φ, M.magnus ⟨e, he⟩ - 1 ∈ V) :
    ∃ n : ℕ, maximalIdeal Λ ^ n • ⊤ ≤ V := by
  obtain ⟨c, hc, y, hy⟩ := exists_not_dvd_trace_mul M h (Large.eventually_forall_conj H)
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_le_of_map_mem h.liesOver ⊤
    (I := V.comap (.toSpanSingleton Λ _ 1)) hp hy fun e _ => by
      rw [← trace_conj_eq, map_mul, map_sub, map_one, M.conj_magnus]
      exact hV (M.complex.trace.smulRight 1 ∘ₗ .mulRight Λ (M.conj e y)) (hc e (MulAut.conjNormal e c).2)
  exact ⟨n, Submodule.smul_le.2 fun a ha x _ => by simpa using hV (.mulRight Λ x) (hn ha)⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
