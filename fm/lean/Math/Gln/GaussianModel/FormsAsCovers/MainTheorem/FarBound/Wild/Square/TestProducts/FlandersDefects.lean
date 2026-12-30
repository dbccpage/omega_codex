import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.NarrowFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.NearlyStableFamilies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.LosTheorem
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FibredModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ProductLimitModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.ToeplitzFolnerShifts

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Set Filter Topology Diagonal Robustness.Compare
open Grand.Variety (emb Consts Serves ev od)
open Robustness.Bridge (ulim tendsto_ultralimit₂ ultralimit_le lies_image)
open QuaternionForms (Gauge)
open scoped ENNReal NNReal Pointwise

local notation "𝔖" => Laurent.Sym
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P ι J : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {ε : ℝ} {δ : ℝ≥0∞}

local notation "𝔽" => X.self.Fn

theorem exists_range (A : Native X) (a b : 𝔽) : ∃ c, ‖c‖ ≤ ‖a‖ + ‖b‖ ∧ (A.y a).range ≤ (A.y c).range ∧ (A.y b).range ≤ (A.y c).range := by
  obtain ⟨c, l, r, le⟩ := Grand.Variety.exists_ideal_sup X.self.C a b
  obtain ⟨⟨_, rfl⟩, _, rfl⟩ : c ∣ a ∧ c ∣ b := ⟨l (dvd_refl a), r (dvd_refl b)⟩
  exact ⟨c, le, map_mul A.y .. ▸ LinearMap.range_comp_le_range .., map_mul A.y .. ▸ LinearMap.range_comp_le_range ..⟩

theorem within_div {A : Native X} {U W : A.Sub} {σ : 𝔽ˣ} {c : 𝔽} {m : ℝ≥0} (full : A.Full W) (le : 𝔤 W ⊥ ≤ m) (den : Within A ε δ (W.map (A.y σ)) W)
    (num : Within A ε δ (U.map (A.y (σ * c))) W) : Within A (ε + ε) (δ + (δ + .ofReal (ε + ε) * m)) (U.map (A.y c)) W := by
  obtain ⟨⟨a, la, den⟩, b, lb, num⟩ := And.intro den num
  obtain ⟨y, small, x, z⟩ := exists_range A a b
  replace small := (OpField.rank_mul_le_right σ⁻¹.1 y).trans (small.trans (add_le_add la lb))
  have fin := ne_top_of_le_ne_top ENNReal.coe_ne_top le
  have same := (𝔤).map_eq ((Module.End.isUnit_iff _).1 (σ.isUnit.map A.y)).1
  have range : (A.y (σ⁻¹.1 * y)).range.map (A.y σ) = (A.y y).range := by rw [← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← map_mul, σ.mul_inv_cancel_left]
  refine ⟨_, small, ?_⟩
  rw [← same, Submodule.map_sup, range, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul]
  refine (Gauge.triangle _ _ (W ⊔ (A.y y).range) _).trans (add_le_add ((Gauge.anti_right _ (sup_le_sup_left z _)).trans num) ((Gauge.sup_le_add ..).trans ?_))
  rw [(𝔤).eq_zero (le_sup_right : (A.y y).range ≤ _), add_zero]
  have image : 𝔤 (W.map (A.y σ)) (A.y y).range = 𝔤 W (A.y (σ⁻¹.1 * y)).range := range ▸ same ..
  refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top fin (image.trans_le (Gauge.anti_right _ bot_le))) ?_
  rw [← Gauge.sup_left, sup_comm, Gauge.sup_left, image, add_comm δ, ← add_assoc]
  refine add_le_add ((Gauge.anti_right _ bot_le).trans ((Gauge.triangle _ _ (W ⊓ (A.y (σ⁻¹.1 * y)).range) _).trans (add_le_add (Gauge.self_inf ..).le ?_)))
    ((Gauge.anti_right _ (sup_le_sup_left x _)).trans den)
  grw [gauge_share X.self.C _ A.y full fin, le, ← ofReal_norm, small]

variable (l : Filter ι) (A : ι → Native X)

def Tames (ε : ℝ) (δ : ℝ≥0∞) (U W : ∀ i, (A i).Sub) (S : Set X.F) : Prop := ∀ T : Set Site, T.Countable → ∃ T₀ : Set Site, T₀.Countable ∧ T ⊆ T₀ᶜ ∧
  ∃ w : ι → 𝔽, (range w).Countable ∧ (∀ᶠ i in l, ‖w i‖ ≤ ε) ∧ ∀ x ∈ AddSubmonoid.closure (S * emb X.k X.F '' {k | Lies T₀ᶜ k}),
    ∀ᶠ i in l, 𝔤 ((U i).map ((A i).y (X.self.embed x))) (W i ⊔ ((A i).y (w i)).range) ≤ δ

variable {l A}

theorem exists_sites {F : Type} [OpField F] {S : Set F} (c : S.Countable) : ∃ T : Set Site, T.Countable ∧ ∀ s ∈ S, Lies T s := by
  choose T _ count lies using fun s : F => (OpField.lies s).exists_countable
  exact ⟨_, c.biUnion fun s _ => count s, fun s m => (lies s).mono (subset_biUnion_of_mem m)⟩

theorem exists_away {T V W : Set Site} (t : T.Countable) (v : V.Countable) (w : W.Countable) (off : T ⊆ Vᶜ) : ∃ g : 𝔖, (∀ s ∈ V, g s = s) ∧ g '' T ⊆ Wᶜ := by
  obtain ⟨g, fix, away⟩ := GaussianFoundations.Limit.exists_into v t (show (Wᶜ \ V).Infinite from fun f => not_countable_univ (((f.countable.union v).union w).mono (by grind)))
  exact ⟨g, fix, away.trans (union_subset (fun _ m => (off m.1 m.2).elim) le_rfl)⟩

theorem full_embed {A : Native X} {U : A.Sub} (h : A.Full U) (k) : U ≤ U.comap (A.y (X.self.embed (emb X.k X.F k))) := Robustness.Bridge.embed_emb (X := X) k ▸ h _

set_option maxHeartbeats 800000 in
theorem Tames.mixed [Fintype J] {U W : Bool → ∀ i, (A i).Sub} {S : Set X.F} (h : ∀ b, Tames l A ε δ (U b) (W b) S) (pos : δ ≠ 0) (fin : δ ≠ ∞)
    (full : ∀ i, (A i).Full (U false i) ∧ ∀ b, (A i).Full (W b i)) {s : J → X.F} (mem : ∀ j, s j ∈ S) {u : J → 𝔽} {V : Set Site} (apart : ∀ j, Lies V (u j) ∧ Lies Vᶜ (s j))
    (exact : ∀ (g : 𝔖) j, ∀ᶠ i in l, U false i ≤ (U true i).comap ((A i).y (g • u j)) ∧ W false i ≤ (W true i).comap ((A i).y (g • u j))) (k : J → X.k) :
    ∀ᶠ i in l, Within (A i) (ε + ε) (3 * δ) ((U false i).map ((A i).y (∑ j, u j * X.self.embed (s j * emb X.k X.F (k j))))) (W true i) := by
  refine mem_iff_ultrafilter.2 fun 𝒰 le => ?_
  obtain ⟨Tu, su, cu, lu⟩ := (lies_pi.2 (apart · |>.1)).exists_countable
  obtain ⟨Ts, ss, cs, ls⟩ := (lies_pi.2 (apart · |>.2)).exists_countable
  obtain ⟨Tk, ck, lk⟩ := exists_sites (countable_range k)
  choose T count off w few small bound using fun b => h b _ (cu.union ck)
  have ct := countable_iUnion count
  replace off : Tu ∪ Tk ⊆ (⋃ b, T b)ᶜ := by simpa only [compl_iUnion, subset_iInter_iff] using off
  let 𝒞 := AddSubmonoid.closure (S * emb X.k X.F '' {k | Lies (⋃ b, T b)ᶜ k})
  replace bound (b) (x : 𝒞) := (bound b x (AddSubmonoid.closure_mono (mul_subset_mul_left (image_mono fun _ l =>
    Lies.mono l (compl_subset_compl.2 (subset_iUnion T b)))) x.2)).filter_mono le
  let B (i) := W false i ⊔ ((A i).y (w false i)).range
  let f (x : X.F) (i) := 𝔤 ((U false i).map ((A i).y (X.self.embed x))) (B i)
  obtain ⟨ρ, z, many⟩ := ENNReal.exists_pos_mul_lt (a := Fintype.card J * 2) (by finiteness) pos
  obtain ⟨x, top⟩ := lt_iSup_iff.1 ((ENNReal.lt_add_right (ne_top_of_le_ne_top fin (iSup_le fun x : 𝒞 => ultralimit_le (f := f x) (bound false x))) z.ne').trans_eq (ENNReal.iSup_add _))
  obtain ⟨Tx, cx, lx⟩ := exists_sites ((few false).insert (X.self.embed x))
  obtain ⟨g, fix, away⟩ := exists_away cu (ct.union cs) cx fun _ m => Or.rec (off (.inl m)) (ss · (su m))
  choose v terms using (mk₂_surjective <| u ·)
  obtain ⟨e, all⟩ := countable_iff_exists_subset_range.1 (countable_range v.uncurry)
  obtain ⟨_, ⟨θ, rfl⟩, lθ, swap⟩ := Serves.out (K := X.k) g _ e (ct.union cs) fix
  replace swap (j) : X.self.embed (emb X.k X.F θ) * u j = g • u j * X.self.embed (emb X.k X.F θ) := by
    rw [← terms, smul_mk₂, show X.self.embed (emb X.k X.F θ) = mk₂ fun _ => emb X.k X.F θ from rfl, ← map_mul, ← map_mul]
    exact congrArg mk₂ (funext fun q => let ⟨n, (eq : e n = v j q)⟩ := all ⟨(j, q), rfl⟩; show _ * v j q = g • v j q * _ from eq ▸ swap n)
  have lies (j) : Lies (⋃ b, T b)ᶜ (θ.1 * k j) := (lying X.k _).mul_mem (lθ.mono (compl_subset_compl.2 subset_union_left)) ((lk _ ⟨j, rfl⟩).mono (subset_union_right.trans off))
  let c (j) := s j * emb X.k X.F (θ.1 * k j)
  let r (j i) := 𝔤 ((U false i ⊓ (B i).comap ((A i).y (X.self.embed x))).map ((A i).y (X.self.embed (c j)))) ((U false i).map ((A i).y (X.self.embed x)) ⊔ B i)
  have rest (j) : ulim 𝒰 (r j) ≤ 2 * ρ := by
    obtain ⟨⟨κ⟩, Tc, cc, lc⟩ := And.intro (Transport.Toeplitz.nonempty_units X.k (Fin 2)) (exists_sites (countable_singleton (c j)))
    have : Countable (Matrix (Fin 2) (Fin 2) ℚ) := inferInstanceAs (Countable (_ → _))
    obtain ⟨Tκ, cκ, lκ⟩ := exists_sites (countable_range κ)
    obtain ⟨γ, -, out⟩ := exists_away cκ countable_empty (ct.union (cc.union cx)) (by simp)
    have fresh (m) {T} (l : T ⊆ _ ∪ (Tc ∪ Tx)) : Lies Tᶜ (γ • κ m) := (lies_image γ (lκ _ ⟨m, rfl⟩)).mono (out.trans (compl_subset_compl.2 l))
    have comm (m) : Commute (c j) (emb X.k X.F (γ • κ m)) :=
      ((lc _ rfl).apart ((OpHom.lies_iff _).2 (fresh m (subset_union_left.trans subset_union_right))) disjoint_compl_right).commute
    have old (m) {a} (i : a ∈ insert (X.self.embed x) (range (w false))) : Commute a (X.self.embed (emb X.k X.F (γ • κ m))) :=
      ((lx a i).apart ((OpHom.lies_iff _).2 ((OpHom.lies_iff _).2 (fresh m (subset_union_right.trans subset_union_right)))) disjoint_compl_right).commute
    let x' : 𝒞 := x + ⟨emb X.k X.F (γ • κ (.single 0 1 1)) * c j, AddSubmonoid.subset_closure ⟨_, mem j, _, ⟨_, (lying X.k _).mul_mem (lies j) (fresh (.single 0 1 1) subset_union_left), rfl⟩,
      by rw [← (comm _).eq, map_mul]; exact (mul_assoc ..).symm⟩⟩
    have key : ulim 𝒰 (f x) + (ulim 𝒰 (f x) + ulim 𝒰 (r j)) ≤ 2 * ulim 𝒰 (f x') :=
      le_of_tendsto_of_tendsto' ((tendsto_ultralimit₂ ..).add ((tendsto_ultralimit₂ ..).add (tendsto_ultralimit₂ ..))) (ENNReal.Tendsto.const_mul (tendsto_ultralimit₂ ..) (by simp)) fun i =>
        (congrArg (f x i + ·) (Gauge.sup_left ..)).ge.trans (gauge_nilpotent (Grand.ParametrisedFamilies.gauge _)
          ((A i).y.comp ((X.self.embed.comp (emb X.k X.F)).toRingHom.comp ((MulSemiringAction.toRingHom 𝔖 _ γ).comp κ))) (fun m => (old m (.inl rfl)).map (A i).y)
          (fun m => ((comm m).map X.self.embed).map (A i).y) (fun _ => full_embed (full i).1 _) (fun m => sup_le ((full_embed ((full i).2 false) _).trans (Submodule.comap_mono le_sup_left))
            (by rintro _ ⟨v, rfl⟩; exact Submodule.mem_sup_right ⟨_, congr($((old m (.inr ⟨i, rfl⟩)).map (A i).y) v)⟩)) |>.trans_eq
              (by simp only [f, x', AddSubmonoid.coe_add, map_add, map_mul X.self.embed _ (c j), map_mul (A i).y]; rfl))
    grw [(le_iSup (fun x : 𝒞 => ulim 𝒰 (f x)) x').trans top.le, mul_add, ← add_assoc, ← two_mul] at key
    exact ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top fin (ultralimit_le (bound false x)))) key
  filter_upwards [bound false x, bound true x, (eventually_all.2 small).filter_mono le, (eventually_all.2 (exact g)).filter_mono le,
    (tendsto_finsetSum .univ fun j _ => tendsto_ultralimit₂ 𝒰 (r j)).eventually_le_const (u := δ)
      ((Finset.sum_le_card_nsmul _ _ _ fun j _ => rest j).trans_lt (lt_of_eq_of_lt (by simp; ring) many))] with i low high small exact rest
  obtain ⟨y, n, first, second⟩ := exists_range (A i) (w false i) (w true i)
  have comm (j) {a} (m : a ∈ insert (X.self.embed x) (range (w false))) (v) : (A i).y a ((A i).y (g • u j) v) = (A i).y (g • u j) ((A i).y a v) :=
    congr($(((lx a m).apart ((lies_image g (lu.apply j)).mono away) disjoint_compl_right).commute.map (A i).y) v)
  have eq : ∑ j, u j * X.self.embed (s j * emb X.k X.F (k j)) = X.self.embed (emb X.k X.F θ⁻¹.1) * ∑ j, g • u j * X.self.embed (c j) := by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (Finset.mul_sum ..).symm
    have : c j = emb X.k X.F θ * (s j * emb X.k X.F (k j)) := (congrArg _ (map_mul ..)).trans
      (((ls.apply j).apart ((OpHom.lies_iff _).2 (lθ.mono (compl_subset_compl.2 subset_union_right))) disjoint_compl_right).commute.left_comm _)
    rw [this, map_mul X.self.embed (emb X.k X.F θ), ← mul_assoc (g • u j), ← swap, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, θ.inv_mul, map_one, map_one, one_mul]
  suffices Within (A i) (ε + ε) (3 * δ) ((U false i).map ((A i).y (∑ j, g • u j * X.self.embed (c j)))) (W true i) by
    rw [eq, map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
    exact (this.map _).imp fun _ => .imp_right (Gauge.anti_right _ (sup_le_sup_right (Submodule.map_le_iff_le_comap.2 (full_embed ((full i).2 true) _)) _)).trans
  refine ⟨y, n.trans (add_le_add (small _) (small _)), le_of_le_of_eq (b := δ + (δ + δ)) ?_ (by ring)⟩
  refine (Gauge.triangle _ _ ((U false i ⊓ (B i).comap ((A i).y (X.self.embed x))).map _) _).trans (add_le_add ((Gauge.map_le ..).trans
    ((Gauge.self_inf ..).trans_le ((Gauge.map_left ..).ge.trans low))) ((Gauge.triangle _ _ ((U true i).map ((A i).y (X.self.embed x)) ⊔ (W true i ⊔ ((A i).y y).range)) _).trans
      (add_le_add (le_trans ?_ rest) ((Gauge.sup_le_add ..).trans (by rw [Gauge.self, add_zero]; exact (Gauge.anti_right _ (sup_le_sup_left second _)).trans high)))))
  refine (Gauge.mono_left _ (X' := ⨆ j, ((U false i ⊓ (B i).comap ((A i).y (X.self.embed x))).map ((A i).y (X.self.embed (c j)))).map ((A i).y (g • u j))) ?_).trans
    ((Gauge.iSup_le_sum ..).trans (Finset.sum_le_sum fun j _ => (Gauge.anti_right _ (Submodule.map_le_iff_le_comap.2 (sup_le ?_ (sup_le ?_ ?_)))).trans (Gauge.map_le ..)))
  · rintro _ ⟨v, m, rfl⟩
    rw [map_sum, LinearMap.sum_apply]
    exact Submodule.sum_mem_iSup fun j => ⟨_, ⟨v, m, rfl⟩, congr($(map_mul (A i).y ..) v).symm⟩
  · rintro _ ⟨v, m, rfl⟩; exact Submodule.mem_sup_left ⟨_, (exact j).1 m, comm j (.inl rfl) v⟩
  · exact fun _ m => Submodule.mem_sup_right (Submodule.mem_sup_left ((exact j).2 m))
  rintro _ ⟨v, rfl⟩; exact Submodule.mem_sup_right (Submodule.mem_sup_right (first ⟨_, comm j (.inr ⟨i, rfl⟩) v⟩))

end FormsAsCovers.Summit.Far.Halves.Kept
