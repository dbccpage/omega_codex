import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.OneField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.DeepPrimes
noncomputable section
namespace ArtinSoluble.L.Multivectors.Par
open Filter Topology Polynomial
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {B : Base p} {W : Basic} {d : ℕ} {α : Fin d → ℂ_[p]ˣ}

def Apart (α : Fin d → ℂ_[p]ˣ) : Prop := ∀ i j, i ≠ j → ∀ k : ℤ, (α i).1 ≠ α j * (p : ℂ_[p]) ^ k

theorem Apart.injective (h : Apart α) : α.Injective := fun i j e => by_contra fun n => h i j n 0 (by simp [e])

theorem eventually_ne_pow {x : ℂ_[p]} (x0 : x ≠ 0) (h : ∀ k : ℤ, x ≠ p ^ k) : ∀ᶠ y in 𝓝 x, ∀ k : ℤ, y ≠ (p : ℂ_[p]) ^ k := by
  have fin : {k : ℤ | ‖(p : ℂ_[p])‖ ^ k = ‖x‖}.Subsingleton := fun _ a _ b =>
    zpow_right_injective₀ (norm_pos_iff.2 (NeZero.ne _)) (Z.norm_p_lt_one (p := p)).ne (Eq.trans a (Eq.symm b))
  filter_upwards [fin.finite.eventually_all.2 fun k _ => eventually_ne_nhds (h k),
    (IsUltrametricDist.isOpen_sphere (0 : ℂ_[p]) (norm_ne_zero_iff.2 x0)).mem_nhds (x := x) (by simp)] with y a b k e
  exact a k (by simpa [e] using b) e

theorem Apart.eventually (h : Apart α) {l : Filter ℕ} {β : ℕ → Fin d → ℂ_[p]ˣ} (t : ∀ j, Tendsto (β · j) l (𝓝 (α j))) : ∀ᶠ m in l, Apart (β m) := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun n => ?_
  simpa [inv_mul_eq_iff_eq_mul₀] using ((Units.continuous_val.tendsto _).comp ((t j).inv.mul (t i))).eventually
    (eventually_ne_pow (Units.ne_zero _) (by simpa [inv_mul_eq_iff_eq_mul₀] using h i j n))

theorem Apart.generic (h : Apart α) : Generic fun i => unr K (α i) := fun i j n r =>
  ⟨ϖ K, by simpa [sub_eq_zero, modul, ← zpow_mul, -zpow_neg, mul_comm _ (α j).1] using h i j n _⟩

variable {ϰ : Kˣ →* ℂ_[p]ˣ}

variable (ϰ α) in
def ram : Fin (d + 1) → Kˣ →* ℂ_[p]ˣ := Fin.cons (ϰ / unr K (∏ j, α j)) fun j => unr K (α j)

theorem prod_ram (u) : ∏ i, ram α ϰ i u = ϰ u := by simp [ram, Fin.prod_univ_succ, Finset.prod_zpow]

theorem unram_ram : ∀ j ≠ 0, Unram (ram α ϰ j) := Fin.cases (absurd rfl) fun _ _ => unram_unr _

theorem unram_zero : Unram (ram α ϰ 0) ↔ Unram ϰ := forall₂_congr fun u h => by
  rw [ram, Fin.cons_zero, MonoidHom.div_apply, unram_unr _ u h, div_one]

theorem Apart.generic_ram (h : Apart α) (r : ¬ Unram ϰ) : Generic (ram α ϰ) := by
  obtain ⟨u, a, b⟩ := not_forall₂.1 r
  have o : ord u = 0 := ord_eq_iff.2 (a.trans (zpow_zero _).symm)
  refine Fin.cases (Fin.cases (absurd rfl) fun j _ r => ⟨u, ?_⟩) fun i => Fin.cases (fun _ r => ⟨u, ?_⟩) fun j n => h.generic i j (by simpa using n)
  all_goals simpa [ram, modul, valuation_norm, o, sub_eq_zero, eq_comm (a := (1 : ℂ_[p]))] using b

theorem Apart.isPar_ram (h : Apart α) (r : ¬ Unram ϰ) (s : IsLocallyConstant ϰ) {π : Z.Form} {e ω} (cc : IsCC B π ω)
    (hω : ∀ u, ω (decompositionEmbedding₃ B e (art K u)) = ϰ u) (hH : π.H B.ι (e⁻¹ • B.v₀) = ∏ i, (1 - C (α i).1 * X)) : IsPar B π e (ram α ϰ) where
  smooth := Fin.cases (s.div (smooth_of_unram (unram_unr _))) fun _ => smooth_of_unram (unram_unr _)
  ram := Fin.cases (fun _ => ⟨h.generic_ram r, unram_ram⟩) fun _ n => (n (unram_unr _)).elim
  euler _ a b := by
    rw [hH, Finset.prod_filter, Fin.prod_univ_succ, if_neg (unram_zero.not.2 r)]
    simp [Par.ram, unram_unr, ord_unif a b]
  cen := ⟨ω, cc, fun u => by rw [hω, ← Units.coe_prod, prod_ram]⟩

variable [IsIso B] {L : LimitField p} [B.Over L.toSubgroup] {π : ℕ → Z.Form} {S₀ : Set (Place p)} {O : Coef p} {e : B.PrimesAboveP L → ℕ → GQ}

theorem ofSeq_mem (e : ℕ → GQ) : Place.ofSeq p (fun m => (e m)⁻¹ • B.v₀) ∈ pPlaces p := by
  simp only [place_eq, Hecke.ofSeq_inducedPlace]; exact B.place_mem _

theorem eventually_comp (he : IsEmbSeq e) {χ : Ch L} {χ' k} (l : IsLift B χ χ' k) (f : IsOfFinOrder χ) (v : B.PrimesAboveP L) :
    ∀ᶠ m in NatHyperfilter, ∀ s : v.K.fixingSubgroup, χ' m (decompositionEmbedding₃ B (e v m) s) = χ (B.loc L v.emb s) := Z.los fun s => by
  obtain ⟨x, t⟩ : ∃ x, Tendsto s NatHyperfilter (𝓝 x) := ⟨_, ((hyperfilter ℕ).map s).le_nhds_lim⟩
  have key (y : L.toSubgroup) (g) (h : ofSeq p g = y) : ∀ᶠ m in NatHyperfilter, χ' m (g m) = χ y := by
    obtain ⟨y, hy⟩ := y; subst h; exact l.eventually_eq f g hy
  have c := tendsto_div_nhds_one_iff.2 (((map_continuous χ).comp (map_continuous (B.loc L v.emb))).continuousAt.tendsto.comp t)
  filter_upwards [key ((⟨_, he v⟩ : L.toSubgroup)⁻¹ * B.loc L v.emb x * ⟨_, he v⟩) _
    ((ofSeq_decompositionEmbedding (B := B) (e v) (tendsto_subtype_rng.1 t)).trans (Hecke.dec_change B v.emb ..)), c.eventually Hecke.eventually_root] with m a b
  rw [a, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  refine congrArg _ (div_eq_one.1 (b ?_)).symm
  simp only [Function.comp, ← _root_.map_div χ]
  exact (MonoidHom.mk' (fun χ : Ch L => χ _) fun _ _ => rfl).isOfFinOrder f

theorem smooth_cen (h : IsLim B W L π S₀ O) (g) : IsLocallyConstant (B.comp g (cen B L π)) :=
  smooth_of_fin ((MonoidHom.mk' (fun χ : Ch L => B.comp g χ) fun _ _ => rfl).isOfFinOrder h.isFix_cen.fin)

theorem prod_eq_cen (h : IsLim B W L π S₀ O) (he : IsEmbSeq e) (v : B.PrimesAboveP L) : ∀ᶠ m in NatHyperfilter, ∀ η : Fin W.N → v.Kˣ →* ℂ_[p]ˣ,
    IsPar B (π m) (e v m) η → ∀ u, ∏ i, η i u = B.comp v.emb (cen B L π) u := by
  obtain ⟨ω, l, cc⟩ := h.cen_spec
  filter_upwards [cc, eventually_comp he l h.isFix_cen.fin v, he.eventually_decompositionEmbedding_mem_iff h.field] with m cc k hK η par u
  obtain ⟨ω', cc', k'⟩ := par.cen
  rw [Units.ext_iff, Units.coe_prod, ← k', LimitFieldTwists.cc_unique cc' cc _ ((hK v _).2 (art _ u).2), k]; rfl

end ArtinSoluble.L.Multivectors.Par
