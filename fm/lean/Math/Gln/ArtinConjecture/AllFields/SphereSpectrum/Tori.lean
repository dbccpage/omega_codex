import Gln.ArtinConjecture.AllFields.SphereSpectrum.Tori.NeatQuotient
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Tori.NonsplitSubmodule
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.LayerDefs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open ArtinSoluble Fld BaseChange₃
variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p}

theorem DeepPrimeTori.mod_zero {k} {a : ℤ_[p]} : PadicInt.toZModPow k a = 0 ↔ (p : ℤ_[p]) ^ k ∣ a := by rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem DeepPrimeTori.layer_le {F F₁ F₂ : Fld E} {ψ : F.G → ℤ_[p]} {ψ₁ : F₁.G → ℤ_[p]} {ψ₂ : F₂.G → ℤ_[p]} {k l} (h₁ : IsLayer ψ k ψ₁) (h₂ : IsLayer ψ l ψ₂) (le : k ≤ l) :
    F₂ ≤ F₁ := fun g m => (h₁.mem_iff ⟨g, h₂.le m⟩).2 ((pow_dvd_pow _ le).trans ((h₂.mem_iff _).1 m))

theorem exists_layers {F : Fld E} {S : F.Lev} {ψ : F.G → ℤ_[p]} (h : ψ ∈ S.homs ℤ_[p]) :
    ∃ (L : ℕ → Fld E) (ψ' : ∀ k, (L k).G → ℤ_[p]), ∀ k, IsLayer ψ k (ψ' k) := by
  suffices ∀ k, ∃ (F' : Fld E) (ψ' : F'.G → ℤ_[p]), IsLayer ψ k ψ' by choose L ψ' l using this; exact ⟨L, ψ', l⟩
  intro k
  let f : F.G →* Multiplicative (ZMod (p ^ k)) := .mk' (fun g => .ofAdd (PadicInt.toZModPow k (ψ g))) (by simp [h.1])
  have le := Subgroup.map_subtype_le f.ker
  have e (g : F.G) : ↑g ∈ f.ker.map F.G.subtype ↔ (p : ℤ_[p]) ^ k ∣ ψ g := (Subgroup.mem_map_iff_mem F.G.subtype_injective).trans DeepPrimeTori.mod_zero
  choose ψ' q using fun g : f.ker.map F.G.subtype => (e ⟨g, le g.2⟩).1 g.2
  exact ⟨⟨⟨f.ker.map F.G.subtype, F.K.isOpen.isOpenMap_subtype_val _ (((Qb.isLocallyConstant_toZModPow k).comp_continuous (S.mem_homs_padic.1 h).2.1).isOpen_fiber 0)⟩,
    F.odd, fun _ m => F.le (le m), fun g m => F.mu g (le m)⟩, ψ', le, e, fun g => (q g).symm⟩

theorem layer_unique {F F₁ F₂ : Fld E} {ψ : F.G → ℤ_[p]} {ψ₁ : F₁.G → ℤ_[p]} {ψ₂ : F₂.G → ℤ_[p]} {k} (h₁ : IsLayer ψ k ψ₁) (h₂ : IsLayer ψ k ψ₂) :
    F₁ = F₂ := le_antisymm (DeepPrimeTori.layer_le h₂ h₁ le_rfl) (DeepPrimeTori.layer_le h₁ h₂ le_rfl)

variable {L : ℕ → Fld E} {S : (L 0).Lev} {ψ : (L 0).G → ℤ_[p]} {ψ' : ∀ k, (L k).G → ℤ_[p]} (h : ∀ k, IsLayer ψ k (ψ' k)) {O κ : Type} [CommRing O]
  [PComplete p O] [Field κ] {x : Pt O (S.Tor (N + 1)) κ} (t : IsTowerFor ψ x) {w₀ : Place p} (mem : w₀ ∈ S) (deep : w₀.IsDeep (L 0).G) {g₀ : (L 0).G}
  (loc : ↑g₀ ∈ w₀.D) (one : ψ g₀ = 1)
include h t mem deep loc one

theorem exists_lam_basis (W : Type) [CommRing W] [IsCoef p W] : ∃ u : Fin ((N + 1) * inertRank S ψ + 1) → S.Tor (N + 1),
    IsFreeFamily p u ∧ Iwasawa.augIdeal W (lam S ψ w₀ N) = Iwasawa.augIdeal W (Set.range u) := by
  obtain ⟨C⟩ := DeepPrimeTori.nonempty_ctx_of_mem_homs t.hom t.loc
  obtain ⟨u, χ, d, gen⟩ := C.basis (N := N) (C.mem_inert.2 ⟨mem, deep, fun v => one_ne_zero (one.symm.trans (v g₀ loc))⟩)
  have e : Fin ((N + 1) * inertRank S ψ + 1) ≃ Option (Fin (N + 1) × DeepPrimeTori.inert S ψ) := Fintype.equivOfCardEq (by simp; rfl)
  refine ⟨u ∘ e, fun i => ⟨χ (e i), (d _).1, fun j n => (d _).2 _ (e.injective.ne n)⟩, ?_⟩
  have k : (Subgroup.closure (lam S ψ w₀ N)).topologicalClosure = (Subgroup.closure (Set.range u)).topologicalClosure :=
    (C.closure_lam (k := 0) (ψ' := ψ) ⟨le_rfl, fun g => iff_of_true g.2 (by simp), fun g => by rw [pow_zero, one_mul]; rfl⟩).trans gen.symm
  rw [e.surjective.range_comp, ← Iwasawa.augIdeal_topologicalClosure, k, Iwasawa.augIdeal_topologicalClosure]

theorem exists_tori (n : ℕ) (hg : ∀ a ∈ (L n).G, (g₀ : 𝔾 p) * a * (g₀ : 𝔾 p)⁻¹ ∈ (L n).G) :
    let c := torMap (N + 1) ((S.above (h n).le).levelConjugationHom (S.above (h n).le) g₀ hg)
    (∀ t, c^[p ^ n] t = t) ∧ ∃ T : Tori (fun k => (h k).le) S (N + 1) n, (∀ t, T.q n (c t) = T.g (T.q n t)) ∧
      ∀ k ≤ n, (T.q k).toMonoidHom.ker = (Subgroup.closure (lam (S.above (h k).le) (ψ' k) w₀ N)).topologicalClosure := by
  obtain ⟨C⟩ := DeepPrimeTori.nonempty_ctx_of_mem_homs t.hom t.loc
  have T : DeepPrimeTori.IsTower L S g₀ n := ⟨fun k => (h k).le, fun k l le _ => DeepPrimeTori.layer_le (h k) (h l) le,
    fun k _ => .of_hom (fun g => PadicInt.toZModPow k (ψ g)) (by simp [C.add]) (h k).le (fun g => ((h k).mem_iff g).trans DeepPrimeTori.mod_zero.symm) (by simp [one]),
    fun w o g m => ((h n).mem_iff ⟨g, m.2⟩).2 (by rw [(S.mem_homs_padic.1 t.hom).2.2 w o _ m.1]; exact dvd_zero _), w₀, mem, deep.1.not_mem_pPlaces⟩
  obtain ⟨c, neat⟩ := C.exists_exponent_torsion_trivial_at_p (w₀ := w₀) (N := N) (h n).le
  obtain ⟨Q, -, eq, ker⟩ := T.exists_of_subgroup (C.Lam (h n).le w₀ N) c (C.closed _) (fun _ => C.stable (T.base n le_rfl) (h n).le)
    (fun k le t m => C.range (h k) (h n) (T.cyc le le_rfl) le (by
      rwa [funext fun i => (T.iter_apply (p ^ k) t i).trans (T.iter le _)] at m)) neat
  refine ⟨T.order, Q, eq, fun k le => ?_⟩
  rw [ker, C.closure_lam (h k)]
  exact Subgroup.ext fun _ => C.inc_mem (h k) (h n) (T.cyc le le_rfl)

end ArtinAllFields.SphereSpectrum
