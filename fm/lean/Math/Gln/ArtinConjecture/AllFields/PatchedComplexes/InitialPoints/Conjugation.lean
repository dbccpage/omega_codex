import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Values
import Gln.ArtinConjecture.AllFields.Monodromy.Conjugation
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Sd
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
variable {e : ℕ → Bool} {δ : S.Tor (n + 1) →ₜ* Γ} {x : Pt O Γ R}

theorem prod_smul {A M ι : Type} [CommRing A] [Ring M] [Algebra A M] (c : A) (f : ι → M) :
    ∀ z : List ι, (z.map fun l => c • f l).prod = c ^ z.length • (z.map f).prod
  | [] => by simp
  | l :: z => by simp only [List.map_cons, List.prod_cons, prod_smul c f z, smul_mul_smul_comm, List.length_cons, pow_succ']

theorem val_equiv {A : Type} [CommRing A] {x : A →+* R} {Y Y' : Cx A} (f : HomotopyEquiv Y' Y) {z b : Y ⟶ Y} {z' a : Y' ⟶ Y'} {j r}
    (h : OperatorCalculus.Cuts x z j) (hz : OperatorCalculus.Null x (z' ≫ f.hom - f.hom ≫ z)) (ha : OperatorCalculus.Null x (a ≫ f.hom - f.hom ≫ b)) :
    OperatorCalculus.Val x z' j a r ↔ OperatorCalculus.Val x z j b r := by
  have ba := OperatorCalculus.Htpy.null x ⟨f.homotopyInvHomId⟩
  have ab := OperatorCalculus.Htpy.null x ⟨f.homotopyHomInvId⟩
  have k {a b} (h : OperatorCalculus.Null x (a ≫ f.hom - f.hom ≫ b)) : OperatorCalculus.Null x (f.inv ≫ a ≫ f.hom - b) :=
    fun i => OperatorCalculus.RieszCalculus.of_eq (((h i).precomp f.inv).add ((ba i).postcomp b)) (by simp)
  have cb : OperatorCalculus.Null x (z ≫ f.inv - f.inv ≫ z') :=
    fun i => OperatorCalculus.RieszCalculus.of_eq (((null_symm (k hz) i).postcomp f.inv).add ((ab i).precomp (f.inv ≫ z'))) (by simp)
  exact ((h.transport (z := z') ba (fun i => ⟨1, (null_symm ab i).postcomp z'⟩) hz cb).2.2 a r).trans
    ⟨(·.congr (null_self _) (k ha)), (·.congr (null_self _) (null_symm (k ha)))⟩

theorem kills_conv {𝔟 : Ideal (Iwasawa O Γ)} {χ : S.LevelClassGroup →ₜ* Γ} {l} (h : Kills 𝔟 χ l) (μ) : Kills 𝔟 χ (conv μ l) := by
  refine ⟨h.1.conv _, fun j hj => ?_⟩
  rw [h.1.integ_conv, mul_comm, ← h.1.integ_conv]
  refine (h.1.conv _).integ_mem _ fun g => ?_
  have := h.2 _ (Ideal.mul_mem_right (of O g) _ hj)
  rwa [map_mul, PolarWords.shift_of, mul_left_comm, ← Algebra.smul_def, h.1.integ_linear.map_smul, smul_eq_mul,
    Ideal.unit_mul_mem_iff_mem _ ((Group.isUnit _).map _), ← h.1.integ_conv, (h.1.conv _).integ_of] at this

variable (H : Pa.Imports) (hS : S.Polar)
include H hS

theorem exists_both (par : IsPar δ) {𝔰 : Ideal (Iwasawa O Γ)} [𝔰.IsPrime] (seed : S.IsSeedPt (𝔰.comap (push O δ))) {μ}
    (d : mapCoeff _ (Ideal.Quotient.mk 𝔰) μ ∣ mapCoeff _ (Ideal.Quotient.mk 𝔰) (Pa.tail δ le_rfl 0)) :
    ∃ z, Pa.IsSeedWord δ 𝔰 z ∧ ∀ l ∈ z, integ μ l ∉ 𝔰 := by
  obtain ⟨z, h⟩ := H.exists_seedWord hS.1 hS.2 par seed
  obtain ⟨V, d⟩ := d
  obtain ⟨V, rfl⟩ := mapCoeff_surjective Ideal.Quotient.mk_surjective V
  rw [mul_comm, ← map_mul] at d
  have (l) (m : l ∈ z) : ∃ W, integ (Pa.tail δ le_rfl 0) (conv W l) ∉ 𝔰 ∧ integ μ (conv W l) ∉ 𝔰 := by
    have hl := h.letter l m
    have a := h.unit l m
    have b : integ (V * μ) l ∉ 𝔰 := by rwa [← Ideal.Quotient.eq_zero_iff_mem, ← integ_eq d hl, Ideal.Quotient.eq_zero_iff_mem]
    simp only [hl.integ_conv]
    by_cases a' : integ μ l ∈ 𝔰
    · by_cases b' : integ (V * Pa.tail δ le_rfl 0) l ∈ 𝔰
      · refine ⟨1 + V, ?_⟩
        simp only [one_add_mul, hl.integ_linear.map_add, Ideal.add_mem_iff_left _ b', Ideal.add_mem_iff_right _ a']; exact ⟨a, b⟩
      · exact ⟨V, b', b⟩
    · exact ⟨1, by rwa [one_mul], by rwa [one_mul]⟩
  choose! W a b using this
  refine ⟨z.map fun l => conv (W l) l, ⟨⟨List.forall_mem_map.2 fun l m => (h.letter l m).conv _, List.forall_mem_map.2 a, fun i => ?_⟩,
    hS.1, par, ‹_›, seed⟩, List.forall_mem_map.2 b⟩
  obtain ⟨_, m, k⟩ := h.polar i
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 m
  refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hl), ?_⟩
  rw [← (h.letter l hl).conv_mul, mul_comm, (h.letter l hl).conv_mul]; exact kills_conv k _

variable {g : 𝔾 p} (A : S.ConjBy S g)

theorem tail_conj {δ' : S.Tor (n + 1) →ₜ* Γ} (h : ∀ i a, x.chr (δ' (S.glob i a)) = x.chr (δ (S.glob i (A.onCl a)))) :
    mapCoeff _ x (push _ A.onCl (Pa.tail δ' le_rfl 0)) ∣ mapCoeff _ x (Pa.tail δ le_rfl 0) := by
  have k := H.ample_zeta hS.1
  have d : push O A.onCl (Pa.katz S) ∣ Pa.katz S := (map_dvd _ k.dvd).trans (.trans (by rw [push_mapCoeff]; exact map_dvd _ A.zeta.symm.dvd) k.symm.dvd)
  simp only [Patched.tail, map_prod, ← push_mapCoeff, map_shift, PolarWords.comp_lower]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => .trans (dvd_of_eq ?_) (map_dvd _ d)
  rw [← Pt.pull_apply, Pt.taylor_pull, Pt.pull_pull, Pt.pull_congr x (φ := δ'.comp (S.glob i)) (ψ := (δ.comp (S.glob i)).comp A.onCl) (h i)]; rfl

theorem exists_conj {𝔰 : Ideal (S.𝔸 O (n + 1))} (s : S.IsSeedPt 𝔰) :
    ∃ z, Pa.IsSeedWord (.id _) 𝔰 z ∧ Pa.IsSeedWord (torMap _ A.onH) 𝔰 (z.map (· ∘ A.onCl)) := by
  have := s.prime
  have hU := Fld.Lev.Ample.hypU hS.1
  have c (i : Fin (n + 1)) (a) : Fld.Lev.Sd.ch 𝔰 (torMap _ A.onH (S.emb i (S.sec a))) = Fld.Lev.Sd.ch 𝔰 (S.emb i (S.sec (A.onCl a))) := by
    rw [torMap_emb, ← div_eq_one, ← map_div, ← map_div, Fld.Lev.Sd.character_eq_one_iff_sub_one_mem]
    exact (eis_le_iff.1 s.eis_le).2 i _ (by rw [mem_U, map_div, A.art_onH_eq_onCl_art, hU.artin_section, hU.artin_section, div_self'])
  obtain ⟨z, h, u⟩ := exists_both H hS par_id (𝔰 := 𝔰) (by rwa [comap_id]) (tail_conj H hS A (δ' := torMap _ A.onH) c)
  obtain ⟨z', h', u'⟩ := exists_both H hS (δ := torMap _ A.onH) ⟨torMap _ A.inv.onH, fun t => funext fun i => A.inv_onH (t i)⟩ (A.isSeedPt hU s)
    (tail_conj H hS A.inv (δ' := .id _) fun i a => ((c i _).trans (by rw [A.onCl_inv]; rfl)).symm)
  have inv (a) : A.inv.onCl (A.onCl a) = a := by simpa only [inv_inv] using A.inv.onCl_inv a
  refine ⟨z ++ z'.map (· ∘ A.inv.onCl), ⟨adapted_pad h.1 (List.subset_append_left _ _) fun l m => (List.mem_append.1 m).imp_right fun m => ?_,
    h.2, h.3, h.4, h.5⟩, ?_⟩
  · obtain ⟨l, k, rfl⟩ := List.mem_map.1 m
    exact ⟨(h'.letter l k).comp _, by rw [← (h'.letter l k).integ_push]; exact u' l k⟩
  rw [List.map_append, show (z'.map (· ∘ A.inv.onCl)).map (· ∘ A.onCl) = z' by simp only [List.map_map, Function.comp_def, inv, List.map_id']]
  refine ⟨adapted_pad h'.1 (List.subset_append_right _ _) fun l m => (List.mem_append.1 m).symm.imp_right fun m => ?_, h'.2, h'.3, h'.4, h'.5⟩
  obtain ⟨l, k, rfl⟩ := List.mem_map.1 m
  exact ⟨(h.letter l k).comp _, by rw [← (h.letter l k).integ_push]; exact u l k⟩

theorem val_conj {δ'} (eq : δ' = δ.comp (torMap _ A.onH)) {z : List (S.LevelClassGroup → Iwasawa O Γ)} (hz : ∀ l ∈ z, IsLetter l) {j} (h : OperatorCalculus.Cuts x (Pa.on δ e z) j) :
    OperatorCalculus.ideal x (Pa.on δ' e (z.map (· ∘ A.onCl))) j = OperatorCalculus.ideal x (Pa.on δ e z) j ∧
    (∀ w ∉ S, ∀ {i r}, OperatorCalculus.Val x (Pa.on δ e z) j ((Pa.ch δ).hecke _ (F.prime (g • w)) i) r →
      OperatorCalculus.Val x (Pa.on δ' e (z.map (· ∘ A.onCl))) j ((Pa.ch δ').hecke _ (F.prime w) i) r) ∧
    ∃ u, IsUnit u ∧ ∀ {l r}, IsLetter l → OperatorCalculus.Val x (Pa.on δ e z) j ((Pa.ch δ).Z _ S l) r →
      OperatorCalculus.Val x (Pa.on δ' e (z.map (· ∘ A.onCl))) j ((Pa.ch δ').Z _ S (l ∘ A.onCl)) (u * r) := by
  obtain ⟨f, c, a, b⟩ : ∃ (f : HomotopyEquiv ((Pa.ch δ').Y (S.ends e _)) ((Pa.ch δ).Y (S.ends e _))) (c : Oˣ),
      (∀ l, IsLetter l → Inter ⊥ 0 (mat f.hom) ((Pa.ch δ').Z _ S (l ∘ A.onCl)) (algebraMap O (Iwasawa O Γ) c • (Pa.ch δ).Z _ S l)) ∧
      ∀ w ∉ S, ∀ i, Inter ⊥ 0 (mat f.hom) ((Pa.ch δ').hecke _ (F.prime w) i) ((Pa.ch δ).hecke _ (F.prime (g • w)) i) := by
    subst eq; exact (H.ample hS.1 Γ).conj δ e g A.1 A.2 A.3
  have u := c.isUnit.map (algebraMap O (Iwasawa O Γ))
  obtain ⟨M, m⟩ := exists_inters x f.hom
  have w : (Pa.on δ' e (z.map (· ∘ A.onCl)), algebraMap O (Iwasawa O Γ) c ^ z.length • Pa.on δ e z ^ 1) ∈ M := by
    simp only [pow_one, Patched.on, Chains.word, List.map_map]
    rw [← prod_smul]
    exact pair_prod z fun l k => (m _ _).2 (inter_op (a l (hz l k)))
  have k {a b r} (ha) := (val_equiv (a := a) (b := b) (r := r) f (h.pow_smul one_ne_zero ((u.pow z.length).map x)) ((m _ _).1 w) ha).trans
    (OperatorCalculus.val_pow_smul one_ne_zero ((u.pow z.length).map x))
  exact ⟨Ideal.ext fun r => OperatorCalculus.mem_ideal.trans ((k (a := 0) (b := 0) (by rw [Limits.zero_comp, Limits.comp_zero]; exact null_self _)).trans OperatorCalculus.mem_ideal.symm),
    fun w hw i r => (k (inter_op (b w hw i))).2, _, u.map x, fun hl v => (k (inter_op (a _ hl))).2 (v.smul _)⟩

end ArtinAllFields.CyclicPatchedModules.Sd
