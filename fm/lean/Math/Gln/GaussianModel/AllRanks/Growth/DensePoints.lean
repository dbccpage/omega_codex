import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Defs
import Gln.GaussianModel.AllRanks.ShtukaField.ScaleShiftLattice
import Gln.GaussianModel.AllRanks.Heights.Limit
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] [HasCopies L] (W : AllFields τ L) {n : ℕ} [HasField n]

variable (L n) in
abbrev Growth.Lists := Finset (Pos × Cond n) × Finset (Σ m, (Const L).Sub (Fin m))

def Growth.Lists.Covers (s : Lists L n) (t : FarTest L n) : Prop :=
  (∀ y, (t.kind (t.frame y), t.label y) ∈ s.1) ∧ ∃ C ∈ s.2, ∃ e, C.2.reindex e = t.coeff

theorem FarPoint.exists_neutral_model (x : FarPoint n) (s : Growth.Lists L n) : ∃ T : FarModel (Const L) n, ∀ t, s.Covers t → t.value (.id _) T = x.count W t := by
  classical
  obtain ⟨M, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨φ, keeps, -, diag⟩ := Λ.toEquivariantLimit.exists_ext
  have all (w l) : ∃ Z, Λ.To (fun m => (x.model W).scale (-m) w l) Z ∧ Neutral Z := by
    obtain ⟨C, size⟩ : ∃ C, ∀ m : ℕ, Bdl ((x.model W).scale (-m) w l) ∧ ht ((x.model W).scale (-m) w l) / 1 ≤ Real.exp (-m) * C := ⟨_, fun m => by
      have ⟨_, _⟩ := And.intro w.2 (density_pos x.g)
      rw [FarPoint.model_scale, div_one]
      exact (RankTwoForms.Planes.Frame.bdl_model_and_ht_le_scale_mul ..).imp_right (·.trans_eq (by rw [(levels W).scale_width (by positivity), mul_assoc]))⟩
    have lim := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const C).mono_left Nat.hyperfilter_le_atTop
    rw [zero_mul] at lim
    obtain ⟨Z, h⟩ := Λ.exists_lim (Tame.of_ht_le ((lim.eventually_le_const one_pos).mono fun m le => (size m).imp_right (·.trans le)))
    have ⟨b, z⟩ := h.ht_le_of_tendsto (.of_forall size) lim
    exact ⟨Z, h, b, z.antisymm (Degrees.ht_nonneg b)⟩
  choose Z lim neutral using all
  have := φ.neBot_copies keeps (Λ.hasSwaps fun _ => HasCopies.swaps)
  obtain ⟨c, h, h'⟩ := ((s.1.eventually_all.2 fun y _ => φ.eventually_dom (Z y.1 y.2)).and (s.2.eventually_all.2 fun C _ =>
    (φ.eventually_dom (φ ((constants L).incl C.2))).and (φ.eventually_fix ((constants L).incl C.2)))).exists
  have lift {K : Lin} [Tensor K] [Complete K] (G : SubField K) {ι : Type} [Finite ι] {Z : K.Sub ι} (h : G Z) : ∃ X, G.incl X = Z :=
    (G.range_incl.symm ▸ h : G.incl.range Z).imp fun _ => And.right
  choose! T e using fun w l (d : c.dom (Z w l)) => lift (constants L) (c.neutral d (neutral w l))
  refine ⟨T, fun t ⟨m, C, mem, r, eq⟩ => ?_⟩
  have dom (y) := h _ (m y)
  obtain ⟨dom', fix⟩ : c.dom (φ ((constants L).incl t.coeff)) ∧ c (φ ((constants L).incl t.coeff)) = (constants L).incl t.coeff := by
    simp only [← eq, Lax.map_reindex]
    exact ⟨c.dom.reindex (h' C mem).1, (c.emb.map_reindex _ (h' C mem).1).trans (congrArg _ (h' C mem).2)⟩
  let G : SubField M := { c.dom with closed := c.closed, perm_mem := fun g _ => c.dom_perm g }
  let σ : PartialFieldEmb G L := { c.emb with map_perm := fun g _ => c.map_perm g }
  choose K k using fun y => lift G (dom y)
  obtain ⟨C, eq⟩ := lift G dom'
  have a := (solCount_map K C t.frame σ.toSitedFieldEmbedding).trans (solCount_map K C t.frame G.incl).symm
  simp only [PartialFieldEmb.toFEmb_apply, k, eq] at a
  rw [← t.value_map _ _ (constants L).incl]
  refine Eq.trans (congrArg₂ (solCount t.frame) fix.symm (funext fun y => e _ _ (dom y))) (a.trans ?_)
  rw [← solCount_map _ _ _ Λ.toUProd]
  simp only [Λ.to_iff.1 (diag _), Λ.to_iff.1 (lim _ _)]
  exact tendsto_nhds_unique (t.tendsto_value (hyperfilter ℕ) (fun _ => (constants L).incl) fun m => (x.model W).scale (-m))
    (tendsto_const_nhds.congr fun m => (x.sameCounts_scale W _ t).symm)

variable (n) in
theorem Sht.exists_points : ∃ (I : Type) (𝒰 : Ultrafilter I) (σ : SitedFieldEmbedding (Sht W n) (FieldUltrapower 𝒰 (Const L))),
    ∀ {ι : Type} [Finite ι] (C : (Const L).Sub ι), σ (Sht.const W n C) = udiag 𝒰 _ C := by
  classical
  obtain ⟨u, inj, -⟩ := Site.exists_new ℕ Set.countable_empty
  have all (i : FarPoint n × Growth.Lists L n) : ∃ T : FarModel (Const L) n, (∀ w l, On (.range u) (T w l)) ∧ ∀ t, i.2.Covers t → t.value (.id _) T = i.1.count W t := by
    obtain ⟨T, h⟩ := i.1.exists_neutral_model W i.2
    obtain ⟨S, c, on⟩ := Site.exists_large (i.2.1.eventually_all.2 fun y _ => eventually_on (T y.1 y.2))
    obtain ⟨f, inj'⟩ := Set.countable_iff_exists_injOn.1 c
    obtain ⟨g, e⟩ := Site.exists_extend c (inj.comp_injOn inj')
    refine ⟨fun w l => perm g (if On S (T w l) then T w l else ⊥), fun w l => On.mono (On.image (S := S) (by split <;> simp [*]) g)
      (Set.image_subset_iff.2 fun s m => ⟨_, (e s m).symm⟩), fun t m => (solCount_perm _ _ t.frame fun _ => g).trans ?_⟩
    simp only [on _ (m.1 _), ite_true]; exact h t m
  choose T on value using all
  let 𝒰 := Ultrafilter.of (generic W n ×ˢ (atTop ×ˢ atTop : Filter (Growth.Lists L n)))
  have _lim (w l) : HasLim (T · w l) := .of_on (Set.countable_range u) (on · w l)
  have covers (t : FarTest L n) : ∀ᶠ s : Growth.Lists L n in atTop ×ˢ atTop, s.Covers t :=
    ((eventually_all.2 fun _ => eventually_finset_mem_atTop _).prod_mk (eventually_finset_mem_atTop ⟨_, t.coeff.reindex (Fintype.equivFin _)⟩)).mono
      fun _ h => ⟨h.1, _, h.2, (Fintype.equivFin _).symm, by ext; simp⟩
  have h : IsGeneric W (udiag 𝒰 _) fun w l => ulim 𝒰 (T · w l) := fun t =>
    tendsto_nhds_unique (tendsto_solutionCount_ulim 𝒰 t.frame (fun _ => t.coeff) fun i => t.kernels (T i)) <| .mono_left
      (((tendsto_count W t).comp tendsto_fst).congr' (((covers t).prod_inr _).mono fun i m => (value i t m).symm)) (Ultrafilter.of_le _)
  exact ⟨_, 𝒰, h.emb, h.emb_const⟩

end Grand
