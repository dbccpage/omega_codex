import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.MinimalRules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Stabilisation

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration.Seed

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model Far Pairing
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (Z : B.Seed) (S : B.Square) {D E : P → ℝ} {ε δ : ℝ}

local notation "I" => ℕ × ℕ × ℕ
local notation "𝔽" => X.self.Fn

theorem span_seed : span _ (Z.pairing S).seed = span (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.gens S) :=
  le_antisymm (span_le.2 (image2_subset_iff.2 fun _ _ _ m => Submodule.smul_mem _ _ (subset_span m))) (Submodule.span_mono (Z.isPlain S).subset_seed)

theorem diagonalUltrapowerEmbedding_rank [Finite ι] {f : S.E} {g : ι → S.E} {Λ F : I → S.E} {G : ι → I → S.E} {r : ℝ≥0∞} (cD : IsConvex D) (cE : IsConvex E) (a : lim₃ F = lim₃ Λ * diagonalUltrapowerEmbedding f)
    (b : ∀ j, lim₃ (G j) = lim₃ Λ * diagonalUltrapowerEmbedding (g j)) (x : ∀ i, F i • (Z.pairing S).gen D ≤ (Z.pairing S).gen E) (y : ∀ i j, G j i • span _ (Z.gens S) ≤ (Z.pairing S).gen E)
    (h : Rk (f • (Z.pairing S).gen D) (⨆ j, g j • span _ (Z.gens S)) < r) : ∀ᶠ i in tripleUltrafilter, Rk (F i • (Z.pairing S).gen D) (⨆ j, G j i • span _ (Z.gens S)) < r := by
  have := Fintype.ofFinite ι
  obtain ⟨f, rfl⟩ := mk₂_surjective f
  obtain ⟨g, rfl⟩ := mk₂_surjective.comp_left g
  obtain ⟨r₁, -, h, up⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  obtain ⟨ρ, ρ0, up⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 up
  have half := half_pos (NNReal.coe_pos.2 ρ0)
  obtain ⟨θ, θ0, stable⟩ := Z.exists_stable S cE half
  have lim {F f} (e : lim₃ F = lim₃ Λ * diagonalUltrapowerEmbedding (mk₂ f)) : Tendsto (fun i => ‖F i - Λ i * S.embed (f (outer i))‖) tripleUltrafilter (𝓝 0) := by
    rwa [diagonalUltrapowerEmbedding_mk, ← map_mul, UltraPower.mk_eq_mk] at e
  filter_upwards [tendsto_outer.eventually (Z.eventually_frozen S (z := f) (r := r₁) (finite_range g) cD (by rwa [images, iSup_range]) θ0 half),
    ((lim a).add (tendsto_finsetSum .univ fun j _ => lim (b j))).eventually_le_const (u := θ) (by simpa)] with i ⟨w, small, rank⟩ sum
  obtain ⟨v, dvd, le⟩ := exists_dvd_all .univ fun j : Option ι => j.elim (F i) (G · i) - Λ i * S.embed (j.elim f g (outer i))
  rw [Fintype.sum_option] at le
  refine (stable (ev (raise (Λ i))) (ev (raise v)) w (by rw [norm_hom, OpHom.rank_map]; exact le.trans sum) small (x i) (iSup_le (y i)) ?_ ?_).trans_lt
    ((add_le_add rank le_rfl).trans_lt ?_)
  · rw [raise_smul, raise_smul, smul_smul]; exact Z.smul_le_of_dvd S (A := S.E) (dvd none (Finset.mem_univ _)) _
  · rw [raise_smul, raise_smul, iSup_range]
    simp only [Submodule.smul_iSup', smul_smul]
    exact iSup_le fun j => (Z.smul_le_of_dvd S (A := S.E) (f := Λ i * S.embed (g j (outer i))) (g := G j i)
      (dvd_sub_comm.1 (dvd (some j) (Finset.mem_univ _))) _).trans (sup_le_sup_right (le_iSup (G · i • span (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.gens S)) j) _)
  · rwa [add_right_comm, ← ENNReal.ofReal_add half.le half.le, add_halves, add_comm, ENNReal.ofReal_coe_nnreal]

theorem diagonalUltrapowerEmbedding_slight [Finite ι] {C : S.Slight} {L : ι → List (𝔽 × 𝔽)} {σ τ : I → 𝔽} {a b : ι → 𝔽 × 𝔽 → I → 𝔽}
    (h : C.Exact ε (range fun j => ((L j).map fun p => twice S.x p.1 * twice S.y p.2).sum)) (l : ε < δ)
    (e : ∀ j, ∀ p ∈ L j, lim₃ (a j p) = lim₃ σ * diagonalUltrapowerEmbedding p.1 ∧ lim₃ (b j p) = diagonalUltrapowerEmbedding p.2 * lim₃ τ) :
    ∀ᶠ i in tripleUltrafilter, C.Exact δ (range fun j => ((L j).map fun p => twice S.x (a j p i) * twice S.y (b j p i)).sum) := by
  have := Fintype.ofFinite ι
  choose z eq using mk₂_surjective (R := X.F)
  simp only [← Fin.sum_univ_fun_getElem] at h ⊢
  let f (j q) := ∑ k : Fin (L j).length, S.x (z (L j)[k.1].1 q) * S.y (z (L j)[k.1].2 q)
  have value (j) : mk₂ (f j) = ∑ k : Fin (L j).length, twice S.x (mk₂ (z (L j)[k.1].1)) * twice S.y (mk₂ (z (L j)[k.1].2)) := by
    simp only [twice_mk, ← map_mul, ← map_sum, Finset.sum_fn]; rfl
  obtain ⟨η, lo, hi⟩ := exists_between l
  let err (j i) := ∑ k : Fin (L j).length, (‖σ i * X.self.embed (z (L j)[k.1].1 (outer i)) - a j (L j)[k.1] i‖ + ‖X.self.embed (z (L j)[k.1].2 (outer i)) * τ i - b j (L j)[k.1] i‖)
  have lim (j) : Tendsto (err j) tripleUltrafilter (𝓝 (∑ _ : Fin (L j).length, (0 + 0))) := tendsto_finsetSum _ fun k _ => by
    obtain ⟨x, y⟩ := e j _ (List.getElem_mem k.2)
    rw [← eq (Prod.fst _), diagonalUltrapowerEmbedding_mk, ← map_mul, eq_comm, UltraPower.mk_eq_mk] at x
    rw [← eq (Prod.snd _), diagonalUltrapowerEmbedding_mk, ← map_mul, eq_comm, UltraPower.mk_eq_mk] at y
    exact x.add y
  filter_upwards [tendsto_outer.eventually (Square.Slight.Exact.eventually (C := C) (Z := range f) (by simpa only [← range_comp', value, eq] using h) (finite_range f)
    (forall_mem_range.2 fun j => by simpa only [Finset.sum_fn] using Square.IsShort.sum (S := S) (s := .univ) fun (k : Fin (L j).length) _ =>
      (Square.IsShort.x (z (L j)[k.1].1)).mul_y (z (L j)[k.1].2)) lo),
    ((tendsto_finsetSum .univ fun j _ => lim j).const_mul (Fintype.card ι : ℝ)).eventually_le_const (u := δ - η) (by simpa)] with i slight small
  refine (Square.Slight.Exact.congr (f := fun j => twice S.x (σ i) * S.embed (f j (outer i)) * twice S.y (τ i)) (δ := ∑ j, err j i)
    (((Square.Slight.Exact.embed slight (toFinite _)).mul (σ i)).of_span (finite_range _) (range_subset_iff.2 fun j =>
      Submodule.smul_mem _ (op (τ i)) (subset_span ⟨_, ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩, rfl⟩))) fun j => ?_).mono (by linarith)
  refine .mono ?_ (Finset.single_le_sum (f := (err · i)) (fun _ _ => by positivity) (Finset.mem_univ j))
  simp only [f, err, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Square.Slight.Exact.biUnion .univ fun _ _ => .near C le_rfl le_rfl).of_span (finite_singleton _)
    (singleton_subset_iff.2 (sum_mem fun k m => subset_span (mem_biUnion m ?_)))
  simp only [mem_singleton_iff, map_mul, S.embed_x, S.embed_y, mul_assoc]

def contactTransfer {C : S.Slight} {T : (Z.pairing S).Contacts} (same : T.Slight = C.Exact) : Thaws T where
  hom := diagonalUltrapowerEmbedding
  x := diagonalUltrapowerEmbedding_twice S.x
  y := diagonalUltrapowerEmbedding_twice S.y
  modulus c p :=
    let ⟨_, _, z, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
    (Z.exists_modulus S c (ENNReal.ofReal_pos.1 z)).imp fun _ => .imp_right fun h v k => le_trans (by rw [LinearMap.range_eq_map]; rfl)
      ((h (ev (raise v)) (by rwa [norm_hom, OpHom.rank_map])).trans l.le)
  copy γ f N D D' fin := by
    obtain ⟨θ, -, conj⟩ := Z.exists_conj S γ (fin.insert f).countable countable_empty (by simp)
    refine le_trans (Rk.mono (conj _ (.inl rfl) _ ((Z.isFree S).y_mem · _)).le ?_) (Rk.map_le ((Z.pairing S).act (twice S.y θ)) ..)
    simp only [Pairing.image, Submodule.map_iSup]
    exact iSup₂_le fun f m => le_iSup₂_of_le (γ • f) ⟨f, m, rfl⟩ (conj f (.inr m) _ ((Z.isFree S).y_mem · _)).ge
  rank cD cE a b x y h := by
    simp only [Pairing.image, iSup_range]
    rw [span_seed] at h ⊢
    exact Z.diagonalUltrapowerEmbedding_rank S cD cE a b x (fun i j => Submodule.map_le_iff_le_comap.2 fun u m => y i j u (seed_le ((Z.span_seed S).ge m))) h
  slight := by rw [same]; exact diagonalUltrapowerEmbedding_slight S

end FormsAsCovers.Summit.Diagonal.Fibration.Seed
