import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TorusLayers.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TorusHomComponents
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {ψ ξ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n N : ℕ} {w₀ : Place p}

theorem comp_bar (_hψ : ψ ∈ S.homs ℤ_[p]) (v : S.primes) (h : S.H) :
    comp S (bar ψ) v h = PadicInt.toZMod (comp S ψ v h) := rfl

theorem seen_bar (h : IsTwin S ψ ξ) {t : S.Tor (N + 1)} (ht : t ∈ seen S (bar ψ) w₀ N) :
    ∃ a ∈ seen S ψ w₀ N, ∃ b, t = a * b ^ p := by
  choose b hb using fun i => exists_div_p h (t i)
  refine ⟨t / (b : S.Tor (N + 1)) ^ p, fun i v => ?_, b, (div_mul_cancel _ _).symm⟩
  refine (ht i v).imp_left fun k => ?_
  rw [comp_bar h.hom, toZMod_eq_zero] at k
  exact (hb i v).1 k

theorem seen_bar₂ (h : IsTwin S ψ ξ) {t : S.Tor (N + 1)} (ht : t ∈ seen S (bar ψ) w₀ N ∩ seen S (bar ξ) w₀ N) :
    ∃ a ∈ seen S ψ w₀ N ∩ seen S (ψ + ξ) w₀ N, ∃ b, t = a * b ^ p := by
  choose b hb using fun i => exists_div_p h (t i)
  have key : ∀ i v, (comp S ψ v ((t / (b : S.Tor (N + 1)) ^ p) i) = 0 ∧ comp S ξ v ((t / (b : S.Tor (N + 1)) ^ p) i) = 0) ∨
      i = 0 ∧ v.1 = F.prime w₀ := fun i v => by
    rcases ht.1 i v with k | k
    · rcases ht.2 i v with k' | k'
      · rw [comp_bar h.hom, toZMod_eq_zero] at k
        rw [comp_bar h.hom', toZMod_eq_zero] at k'
        exact .inl ⟨(hb i v).1 k, (hb i v).2 k'⟩
      · exact .inr k'
    · exact .inr k
  refine ⟨t / (b : S.Tor (N + 1)) ^ p, ⟨fun i v => (key i v).imp_left And.left, fun i v => (key i v).imp_left fun k => ?_⟩,
    b, (div_mul_cancel _ _).symm⟩
  change ψ _ + ξ _ = 0
  exact (congrArg₂ (· + ·) k.1 k.2).trans (add_zero 0)

theorem not_van_of_layer (l : IsLayer ψ n ψ') {w : Place p} (h : ¬ Van ψ' w) : ¬ Van ψ w := fun k => h fun g hg => by
  have e := l.eq g
  rw [k (res l.le g) hg] at e
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

theorem lam_map (h : IsTwin S ψ ξ) (l : IsLayer ψ n ψ') (w₀ : Place p) :
    (S.above l.le).toTor S _ l.le '' lam _ ψ' w₀ N ⊆ lam S ψ w₀ N := by
  rintro _ ⟨_, ⟨i, w, g, rfl, hd, hv, hg⟩, rfl⟩
  have he : ∀ x, (S.above l.le).toTor S (N + 1) l.le ((S.above l.le).emb i x) = S.emb i ((S.above l.le).mapH S l.le x) := fun x => by
    funext j
    show (S.above l.le).mapH S l.le (Pi.mulSingle (M := fun _ => (S.above l.le).H) i x j) = Pi.mulSingle (M := fun _ => S.H) i ((S.above l.le).mapH S l.le x) j
    exact Pi.apply_mulSingle (fun _ => (S.above l.le).mapH S l.le) (fun _ => map_one _) i x j
  by_cases hw : w ∈ S
  · have hv' := not_van_of_layer l hv
    have hd' : w.IsDeep F.G := by
      rcases h.shallow w hw with k | k | k
      · exact (hv' k).elim
      · exact (hd.1.not_mem_pPlaces k).elim
      · exact k
    by_cases hgD : (g : 𝔾 p) ∈ w.D
    · refine ⟨i, w, res l.le g, ?_, hd', hv', hg.imp_left fun k => ?_⟩
      · rw [he, Lev.levelNormHom_loc _ _ _ (w := w) (show w ∈ S.above l.le from hw) g.2]; rfl
      · rw [← l.eq g, k, mul_zero]
    · refine ⟨i, w, 1, ?_, hd', hv', .inl (hom_one h.hom)⟩
      rw [he, Lev.loc_of_not_mem_D _ fun k => hgD k.1, map_one, OneMemClass.coe_one, loc_one]
  · obtain ⟨w₁, hw₁, hd₁, hv₁⟩ := h.v₀
    refine ⟨i, w₁, 1, ?_, hd₁, hv₁, .inl (hom_one h.hom)⟩
    rw [he, Lev.loc_of_not_mem _ (show w ∉ S.above l.le from hw), map_one, OneMemClass.coe_one, loc_one]

end ArtinAllFieldsProofs.TorusHomComponents
