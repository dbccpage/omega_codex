import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.FixedAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.FreeKernelFormula
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Descent

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Set Diagonal Seeds Pairing
open GaussianFoundations.TestsBoundedBy (odd)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {S : Pairing X} {C : S.Contacts} {p q : S.Rule} {T : Set Site} {D : P → ℝ}

variable (S) in
def Agrees : Prop := ∀ c : X.self.C, S.x (emb _ X.self.Fn c) = S.y (emb _ _ c)

theorem Agrees.exists_conj (h : Agrees S) (γ : 𝔖) {A : Set S.E} (fin : A.Finite) (sub : A ⊆ S.poly D D) : ∃ θ : X.self.Cˣ, ∀ f ∈ A, SemiconjBy (S.x (emb _ X.self.Fn θ.1)) f (γ • f) := by
  let good (L : Finset X.self.Fn) (θ : X.self.C) := ∀ s ∈ L, SemiconjBy (emb _ X.self.Fn θ) s (γ • s)
  have each (f) (m : f ∈ A) : ∀ᶠ L in atTop, ∀ θ, good L θ → SemiconjBy (S.x (emb _ X.self.Fn θ)) f (γ • f) := by
    refine AddSubmonoid.closure_induction ?_ (by simp) (fun _ _ _ _ a b => (a.and b).mono fun _ k θ g => by rw [smul_add]; exact (k.1 θ g).add_right (k.2 θ g)) (sub m)
    rintro _ ⟨a, -, b, -, rfl⟩
    filter_upwards [eventually_ge_atTop {a}, eventually_ge_atTop {b}] with L u v θ g
    rw [smul_mul', ← map_smul, ← map_smul]; exact ((g a (u (by simp))).map S.x).mul_right (h θ ▸ (g b (v (by simp))).map S.y)
  obtain ⟨L, all⟩ := (fin.eventually_all.2 each).exists
  obtain ⟨x, sub⟩ := countable_iff_exists_subset_range.1 L.countable_toSet
  obtain ⟨θ, unit, -, conj⟩ := Serves.out (K := X.self.C) (F := X.self.Fn) γ ∅ x countable_empty (by simp)
  exact ⟨unit.unit, fun f m => all f m θ fun s k => (sub k).elim fun n e => e ▸ conj n⟩

theorem Agrees.copy_le (h : Agrees S) {B c} (𝓢 : S.Scene (B := B) c) (γ : 𝔖) (p : S.Rule) (D Y) :
    𝓢.G (𝓢.row D Y) (𝓢.T.whole (p.copy γ).ker) ≤ 𝓢.G (𝓢.row D Y) (𝓢.T.whole p.ker) := by
  obtain ⟨_, -, s, t, l⟩ := p.deg
  obtain ⟨θ, conj⟩ := h.exists_conj γ (p.finite.insert p.den.1) (insert_subset (AddSubmonoid.subset_closure (mem_image2_of_mem s t)) l)
  let u := S.x (emb _ X.self.Fn θ.1)
  have ideal : S.ideal p.B ≤ (S.ideal (p.copy γ).B).comap (S.act u) := iSup₂_le fun f m => Submodule.map_le_iff_le_comap.2 fun v k =>
    le_image (g := (p.copy γ).B) ⟨f, m, rfl⟩ ⟨_, x_ring convex_zero (emb_mem_sections_zero θ.1) v k, by simpa only [mul_smul] using! congr($((conj f (.inr m)).eq.symm) • v)⟩
  refine (𝓢.G.map_le (𝓢.T.act u) ..).trans' (𝓢.G.mono (fun v m => ⟨S.x (emb _ X.self.Fn θ⁻¹.1) • v, ?_, ?_⟩) ((𝓢.T.map_whole ..).trans_le (𝓢.T.prod_mono ?_ le_rfl)))
  · simpa only [zero_add] using! 𝓢.T.map_lat (D := 0) (emb_mem_sections_zero θ⁻¹.1) D Y ⟨v, m, rfl⟩
  · change S.x _ • _ = v; rw [smul_smul, ← map_mul, ← map_mul, θ.mul_inv, map_one, map_one, one_smul]
  rintro _ ⟨v, m, rfl⟩; refine Rule.mem_ker.2 (?_ : _ • u • v ∈ _)
  rw [p.den_copy, smul_smul, ← (conj _ (.inl rfl)).eq, mul_smul]; exact ideal (Rule.mem_ker.1 m)

theorem ker_le_mul (free : S.IsFree) (h : q.RuleLiesOnSites (range odd \ T)) (k : p.RuleLiesOnSites T) : q.ker ⊔ p.ker ≤ (q * p).ker :=
  have h : q.RuleLiesOnSites Tᶜ := h.mono fun _ => And.right
  sup_le ((rule_comm k h).eq ▸ Rule.le_ker_mul free k h) (Rule.le_ker_mul free h (by simpa))

variable (C D) in
def least (ν : ℝ) : ℝ≥0∞ := ⨅ p : S.Rule, ⨅ _ : C.Slight ν p.B, Rk (S.gen D) p.ker

theorem le_least (free : S.IsFree) {s : C.State} {μ ν} (h : s.Keeps D μ ν) : μ ≤ least C D ν := le_iInf₂ fun p slight =>
  let ⟨γ, on⟩ := p.exists_odd s.countable
  (h (on.mono fun _ => And.right) (C.mono (le_add_of_nonneg_right s.pos.le) le_rfl (C.copy γ slight))).trans
    ((Rk.anti_right (le_sup_left.trans (ker_le_mul free on s.on))).trans_eq (Rule.Rk_copy free γ p D))

end FormsAsCovers.Summit.Far.Slow
