import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.Segments
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SegmentSubmodule
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.UnlinkedSegments
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.ClassTwistDual
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA IsSubquotientOfQuotient
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC IsSeg InD IsSegmentQuotientFamily)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl exists_blocks_refinement emb_le le_of le_iso one_blk sq_iso sum_card exists_sub emb_of BlockInducedRepresentation IsCentralExponent IsGenericRepresentation W1 IsGLWhittakerFunctional)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_eq class_reindex cl_eq_of_rIso iso_of_class_eq₂ good_cl dm cl_out dm_class_eq_card cl_surj Dat ClassProductRelation ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ exists_dat exists_class_embeds_product self_aux forall2_embeds_singleton fam)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {β β' : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} {L M M' A B : List (Cl x)} {φ φ' c d a b : Cl x} {s t K : ℝ}

def twistClass (φ : Cl x) (t : ℝ) : Cl x := cl (φ.out.2.tw t)
theorem twistClass_cl (ρ : Rp (GLv ι x.v)) (t : ℝ) : twistClass (cl ρ) t = cl (ρ.tw t) :=
  let ⟨e, h⟩ := cl_eq.1 (cl_out (cl ρ)); cl_eq.2 ⟨e, tr (reidx_twist_iso _ _ _) (iso_tw _ h)⟩
theorem ind_cl {p : Cl x → Prop} (h : ∀ n (ρ : Rp (GLv (Fin n) x.v)), p (cl ρ)) (φ) : p φ := cl_out φ ▸ h _ _
theorem class_eq_of_iso {ρ ρ' : Rp (GLv ι x.v)} (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : cl ρ = cl ρ' := cl_eq.2 ⟨.refl _, tr (reidx_perm_iso _ _) e⟩
theorem twistClass_twistClass (φ : Cl x) (s t : ℝ) : twistClass (twistClass φ s) t = twistClass φ (s + t) := by
  induction φ using ind_cl with | h n ρ =>
  simp only [twistClass_cl]
  refine class_eq_of_iso ⟨.refl _ _, fun g y => ?_⟩
  show (_ : ℂ) • (_ : ℂ) • ρ.π g y = (_ : ℂ) • ρ.π g y
  rw [smul_smul, ← Complex.cpow_add _ _ (norm_det_ne_zero _), add_comm]; simp
theorem twistClass_zero (φ : Cl x) : twistClass φ 0 = φ := by
  induction φ using ind_cl with | h n ρ => rw [twistClass_cl, Complex.ofReal_zero, AutomorphicComparison.tw_zero]
def mirrorClass (φ : Cl x) : Cl x := cl (du φ.out.2)
theorem mirrorClass_cl (ρ : Rp (GLv ι x.v)) : mirrorClass (cl ρ) = cl (du ρ) :=
  let ⟨e, T, h⟩ := cl_eq.1 (cl_out (cl ρ)); cl_eq.2 ⟨e, by rw [← du_reidx_comm]; exact ⟨T, fun g y => h (it g) y⟩⟩
theorem mirrorClass_mirrorClass (φ : Cl x) : mirrorClass (mirrorClass φ) = φ := by
  induction φ using ind_cl with | h n ρ =>
  simp only [mirrorClass_cl]
  exact class_eq_of_iso ⟨.refl _ _, fun g y => congrArg (ρ.π · y) (invTranspose_invTranspose₃ g)⟩
theorem mirrorClass_twistClass (φ : Cl x) (t : ℝ) : mirrorClass (twistClass φ t) = twistClass (mirrorClass φ) (-t) := by
  induction φ using ind_cl with | h n ρ => simp only [mirrorClass_cl, twistClass_cl, du_tw_eq_tw_neg, Complex.ofReal_neg]
theorem cl_rx' (e : ι' ≃ ι) (ρ : Rp (GLv ι x.v)) : cl (reidx e ρ) = cl ρ := (cl_eq.2 ⟨e, RIso.refl⟩).symm
theorem emb_th {F : Type} [Field F] [NumberField F] {v : Pl F} {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {ρ : Rp (GLv (Fin n) v)} :
    Emb (ParabolicInducedSpace β π 0) ρ → Emb (ParabolicInducedSpace (rv β) (rπ π) 0) (th ρ) := fun ⟨T, a, b, c⟩ => by
  let S : (GLv (Fin n) v → ⨂[ℂ] i, (π i).Y) →ₗ[ℂ] (GLv (Fin n) v → ⨂[ℂ] k, (rπ π k).Y) :=
    LinearMap.funLeft ℂ _ starGL ∘ₗ (NN π).toLinearMap.compLeft _
  have hS : ∀ f, S f = ((NN π) ∘ f) ∘ starGL := fun _ => rfl
  refine ⟨S ∘ₗ T, fun y y' e => a (funext fun h => (NN π).injective ?_), fun y => S2 (b y), fun h y => ?_⟩
  · have := congrFun e (starGL h)
    simp [hS] at this
    exact congrArg _ this
  · refine (congrArg S (c (starGL h) y)).trans (funext fun u => ?_)
    simp [hS, rt, starGL_mul]; rfl
theorem EmbedsInProduct.th : ClassEmbedsInProduct φ L → ClassEmbedsInProduct (mirrorClass φ) (L.map mirrorClass).reverse := by
  rintro ⟨n, ρ, β, π, g, rfl, ⟨d, rfl⟩, e⟩
  refine ⟨n, th ρ, rv β, rπ π, good_reidx _ (good_dual₂ g), (cl_rx' _ _).trans (mirrorClass_cl _).symm,
    ⟨fun k => good_reidx _ (good_dual₂ (d _)), ?_⟩, emb_th e⟩
  simp only [rπ, cl_rx', List.map_ofFn, ← mirrorClass_cl]
  refine List.ext_getElem (by simp [rv]) fun i h1 h2 => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, Function.comp, List.length_ofFn]
  exact congrArg (fun k => mirrorClass (cl (π k))) (Fin.ext (by simp; omega))
def Gd (φ : Cl x) : Prop := ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), ρ.Good ∧ cl ρ = φ
theorem isIrreducibleClass_of_dim_pos (h : 0 < dm φ) : Gd φ := let ⟨ρ, g, e⟩ := cl_surj (Fin (dm φ)) φ h (by simp); ⟨_, ρ, g, e⟩
theorem ProductRelation.gd {q} : ClassProductRelation q φ L → Gd φ := fun ⟨n, ρ, _, _, g, e, _⟩ => ⟨n, ρ, g, e⟩
def IsDualClass₂ (φ φ' : Cl x) : Prop := ∃ (n : ℕ) (ρ ρ' : Rp (GLv (Fin n) x.v)), ρ.Good ∧ ρ'.Good ∧ cl ρ = φ ∧ cl ρ' = φ' ∧ IsDual ρ ρ'
theorem IsDualClass₂.symm : IsDualClass₂ φ φ' → IsDualClass₂ φ' φ := fun ⟨n, ρ, ρ', a, b, c, d, e⟩ => ⟨n, ρ', ρ, b, a, d, c, BernsteinZelevinskyTheory.dual_symm e⟩
theorem isDualClass_of_isDual {ρ ρ' : Rp (GLv ι x.v)} (g : ρ.Good) (g' : ρ'.Good) (h : IsDual ρ ρ') : IsDualClass₂ (cl ρ) (cl ρ') :=
  ⟨_, reindexToFin ρ, reindexToFin ρ', good_reidx _ g, good_reidx _ g', cl_rx' _ _, cl_rx' _ _, AutomorphicRepresentationsGL.ZelevinskyClassification.isDual_reidx _ h⟩
theorem Gd.du : Gd φ → ∃ φ', IsDualClass₂ φ φ' := fun ⟨n, ρ, g, e⟩ => let ⟨ρ', g', h⟩ := exists_dual g; ⟨_, n, ρ, ρ', g, g', e, rfl, h⟩
theorem IsDualClass₂.any {ρ ρ' : Rp (GLv ι x.v)} (g : ρ.Good) (g' : ρ'.Good) : IsDualClass₂ (cl ρ) (cl ρ') → IsDual ρ ρ' := by
  rintro ⟨n, σ, σ', a, b, c, d, h⟩
  obtain ⟨e, he⟩ := cl_eq.1 c
  have h2 := iso_of_class_eq₂ (good_reidx e b) g' ((cl_rx' _ _).trans d)
  exact BernsteinZelevinskyTheory.dual_symm (dual_iso (BernsteinZelevinskyTheory.dual_symm (dual_iso (AutomorphicRepresentationsGL.ZelevinskyClassification.isDual_reidx e h) (sy h2))) (sy he))
theorem IsDualClass₂.dm : IsDualClass₂ φ φ' → dm φ = dm φ' := by rintro ⟨n, σ, σ', a, b, rfl, rfl, -⟩; rw [dm_class_eq_card a, dm_class_eq_card b]
theorem IsDualClass₂.uniq : IsDualClass₂ φ a → IsDualClass₂ φ b → a = b := by
  rintro ⟨n, σ, σ', g, g', rfl, rfl, h⟩ ⟨m, ρ, ρ', k, k', e, rfl, h'⟩
  obtain rfl : m = n := by simpa [dm_class_eq_card k, dm_class_eq_card g] using congrArg LinkedSegments.dm e
  exact class_eq_of_iso (AutomorphicRepresentationsGL.ZelevinskyClassification.dual_uniq g g' k' h (IsDualClass₂.any g k' ⟨m, ρ, ρ', k, k', e, rfl, h'⟩))
theorem productDatum_dual (d : Dat β π L) (h : List.Forall₂ IsDualClass₂ L M) : ∃ π' : ∀ i, Rp (GLv (β.B i) x.v), Dat β π' M ∧ ∀ i, IsDual (π i) (π' i) := by
  obtain ⟨g, rfl⟩ := d
  choose π' g' h' using fun i => exists_dual (g i)
  refine ⟨π', ⟨g', List.ext_getElem (by simp [← h.length_eq]) fun i h1 h2 => ?_⟩, h'⟩
  have := h.get (i := i) (by simpa using h1) h2
  simp only [List.get_eq_getElem, List.getElem_ofFn] at this ⊢
  exact (isDualClass_of_isDual (g _) (g' _) (h' _)).uniq this
theorem EmbedsInProduct.du (h : List.Forall₂ IsDualClass₂ L M) (k : IsDualClass₂ φ φ') : ClassEmbedsInProduct φ L → IsQuotientOfProduct₂ φ' M := by
  rintro ⟨n, ρ, β, π, g, rfl, d, e⟩
  obtain ⟨π', d', h'⟩ := productDatum_dual d h
  obtain ⟨ρ', a, b, c⟩ := BernsteinZelevinskyTheory.emb_dual d.1 d'.1 h' g e
  exact ⟨n, ρ', β, π', a, (isDualClass_of_isDual g a b).uniq k, d', c⟩
theorem IsQuotientOfProduct.du (h : List.Forall₂ IsDualClass₂ L M) (k : IsDualClass₂ φ φ') : IsQuotientOfProduct₂ φ L → ClassEmbedsInProduct φ' M := by
  rintro ⟨n, ρ, β, π, g, rfl, d, e⟩
  obtain ⟨π', d', h'⟩ := productDatum_dual d h
  obtain ⟨ρ', a, b, c⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.quo_dual d.1 d'.1 h' g e
  exact ⟨n, ρ', β, π', a, (isDualClass_of_isDual g a b).uniq k, d', c⟩
theorem exists_forall2_isDualClass (h : ∀ a ∈ L, 0 < dm a) : ∃ M, List.Forall₂ IsDualClass₂ L M := by
  induction L with
  | nil => exact ⟨[], .nil⟩
  | cons a L ih =>
    obtain ⟨M, k⟩ := ih fun a ha => h a (by simp [ha])
    obtain ⟨b, e⟩ := (isIrreducibleClass_of_dim_pos (h a (by simp))).du
    exact ⟨_, .cons e k⟩
def Cu (c : Cl x) : Prop := ∃ (n : ℕ) (σ : Rp (GLv (Fin n) x.v)), SC σ ∧ cl σ = c
theorem Cu.pos : Cu c → 0 < dm c := by rintro ⟨n, σ, h, rfl⟩; rw [dm_class_eq_card h.2.1]; simpa using h.1
theorem Cu.tw (t) : Cu c → Cu (twistClass c t) := by rintro ⟨n, σ, h, rfl⟩; exact ⟨n, _, AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw h _, (twistClass_cl _ _).symm⟩
theorem Cu.th : Cu c → Cu (mirrorClass c) := by rintro ⟨n, σ, h, rfl⟩; exact ⟨n, _, DescendingProductExponents.supercuspidal_dual h, (mirrorClass_cl _).symm⟩
theorem Cu.du : Cu c → IsDualClass₂ c (mirrorClass c) := by
  rintro ⟨n, σ, h, rfl⟩
  obtain ⟨ψ, G⟩ := DescendingProductExponents.psi x
  exact ⟨n, σ, AutomorphicRepresentationsGL.Red.th σ, h.2.1, good_reidx _ (good_dual₂ h.2.1), rfl, (cl_rx' _ _).trans (mirrorClass_cl _).symm, (AutomorphicRepresentationsGL.Ld.sc_unit h G.1 G.2).2⟩
theorem Cu.sc [LinearOrder ι] {ρ : Rp (GLv ι x.v)} : Cu (cl ρ) → SCusp ρ := fun ⟨n, σ, h, e⟩ =>
  let ⟨f, k⟩ := cl_eq.1 e; AutomorphicRepresentationsGL.ZelevinskyClassification.sc_iso k (AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_reidx f h.2.2)
theorem isCuspidalClass_of_supercuspidal [LinearOrder ι] [Nonempty ι] {ρ : Rp (GLv ι x.v)} (g : ρ.Good) (h : SCusp ρ) : Cu (cl ρ) :=
  ⟨_, reindexToFin ρ, ⟨Fintype.card_pos, good_reidx _ g, AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_reidx _ h⟩, cl_rx' _ _⟩
abbrev AllCuspidalClasses (M : List (Cl x)) : Prop := ∀ c ∈ M, Cu c
theorem ProductDatum.sc (d : Dat β π L) (h : AllCuspidalClasses L) (i) : SCusp (π i) := (h _ (d.2 ▸ List.mem_ofFn.2 ⟨i, rfl⟩)).sc
theorem Gd.cs : Gd φ → ∃ M, ClassEmbedsInProduct φ M ∧ AllCuspidalClasses M := by
  rintro ⟨n, ρ, g, rfl⟩
  obtain ⟨γ, τ, h, e⟩ := emb_cusp g
  exact ⟨_, ⟨n, ρ, γ, τ, g, rfl, ⟨fun i => (h i).1, rfl⟩, e⟩, List.forall_mem_ofFn_iff.2 fun i =>
    have := ne_B γ i; isCuspidalClass_of_supercuspidal (h i).1 (SquareIntegrableExponents.supercuspidal_of_cusp (h i).2)⟩
theorem sq_perm (c : AllCuspidalClasses M) (c' : AllCuspidalClasses M') : ClassSubquotientOfProduct φ M → ClassSubquotientOfProduct φ M' → (M : Multiset (Cl x)) = M' := by
  rintro ⟨n, ρ, β, σ, g, rfl, d, s⟩ ⟨m, ρ', β', σ', g', e, d', s'⟩
  obtain rfl : m = n := by simpa [dm_class_eq_card g, dm_class_eq_card g'] using congrArg dm e
  obtain ⟨o, ho⟩ := AutomorphicRepresentationsGL.bernsteinZelevinsky_cuspidal_support x _ ρ β β' σ σ' g (fun i => ⟨d.1 i, ProductDatum.sc d c i⟩) (fun i => ⟨d'.1 i, ProductDatum.sc d' c' i⟩) s
    (subquotient_of_iso s' (iso_of_class_eq₂ g' g e))
  rw [← d.2, ← d'.2, ← Fin.univ_val_map, ← Fin.univ_val_map, ← Multiset.map_univ_val_equiv o, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => cl_eq.2 (ho i)
def sup (φ : Cl x) : Multiset (Cl x) := (Classical.epsilon (fun M : List (Cl x) => ClassEmbedsInProduct φ M ∧ AllCuspidalClasses M) : List (Cl x))
theorem Gd.sup (h : Gd φ) : ∃ M, ClassEmbedsInProduct φ M ∧ AllCuspidalClasses M ∧ sup φ = M := ⟨_, (Classical.epsilon_spec h.cs).1, (Classical.epsilon_spec h.cs).2, rfl⟩
theorem sup_eq (h : ClassSubquotientOfProduct φ M) (c : AllCuspidalClasses M) : sup φ = M := let ⟨_, a, b, e⟩ := (ProductRelation.gd h).sup; e.trans (sq_perm b c a.sq h)
theorem flat (h : ∀ a ∈ L, 0 < dm a) : ∃ Ms, List.Forall₂ ClassEmbedsInProduct L Ms ∧ AllCuspidalClasses Ms.flatten ∧ (Ms.flatten : Multiset _) = (L.map sup).sum := by
  induction L with
  | nil => exact ⟨[], .nil, by simp [AllCuspidalClasses], rfl⟩
  | cons a L ih =>
    obtain ⟨Ms, p, q, r⟩ := ih fun a ha => h a (by simp [ha])
    obtain ⟨M, p', q', r'⟩ := (isIrreducibleClass_of_dim_pos (h a (by simp))).sup
    exact ⟨M :: Ms, .cons p' p, List.forall_mem_append.2 ⟨q', q⟩, by simp [r', ← r]⟩
theorem SubquotientOfProduct.supp (h : ClassSubquotientOfProduct φ L) : sup φ = (L.map sup).sum :=
  let ⟨_, a, b, c⟩ := flat h.dim.2; (sup_eq (h.stage a) b).trans c
theorem Cu.sup (h : Cu c) : sup c = {c} := sup_eq (self_aux h.pos).1.sq (by simpa [AllCuspidalClasses] using h)
theorem Gd.cu (h : Gd φ) : ∀ c ∈ ClassTwistDual.sup φ, Cu c := let ⟨_, _, b, e⟩ := h.sup; fun c k => b c (by simpa [e] using k)
theorem forall2_DU_map_thc (c : AllCuspidalClasses M) : List.Forall₂ IsDualClass₂ M (M.map mirrorClass) := List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a h => (c a h).du)
theorem AllCuspidalClasses.th (c : AllCuspidalClasses M) : AllCuspidalClasses (M.map mirrorClass) := List.forall_mem_map.2 fun a h => (c a h).th
theorem IsDualClass₂.sup (h : IsDualClass₂ φ φ') : sup φ' = (sup φ).map mirrorClass := by
  obtain ⟨M, a, b, e⟩ := Gd.sup (φ := φ) (let ⟨n, ρ, _, g, _, e, _⟩ := h; ⟨n, ρ, g, e⟩)
  rw [e, sup_eq (EmbedsInProduct.du (forall2_DU_map_thc b) h a).sq b.th]; rfl
theorem sup_th (h : Gd φ) : sup (mirrorClass φ) = (sup φ).map mirrorClass := by
  obtain ⟨M, a, b, e⟩ := h.sup
  rw [e, sup_eq (EmbedsInProduct.th a).sq fun c k => b.th c (by simpa using k)]; simp
def ex (φ : Cl x) : ℝ := Classical.epsilon fun t => IsCentralExponent φ.out.2 (dm φ * t)
theorem centralExponent_ex {ρ : Rp (GLv ι x.v)} (g : ρ.Good) (h : 0 < dm (cl ρ)) : IsCentralExponent ρ (Fintype.card ι * ex (cl ρ)) := by
  obtain ⟨e, k⟩ := cl_eq.1 (cl_out (cl ρ))
  obtain ⟨u, hu⟩ := BernsteinZelevinskyTheory.exists_isCentralExponent (good_cl (cl_out (cl ρ)).symm g)
  have : IsCentralExponent (cl ρ).out.2 (dm (cl ρ) * ex (cl ρ)) := Classical.epsilon_spec (p := fun t => IsCentralExponent (cl ρ).out.2 (dm (cl ρ) * t))
    ⟨u / dm (cl ρ), by rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h.ne')]⟩
  rw [← dm_class_eq_card g]; exact (this.rx e).iso k
theorem centralExponent_iff {ρ : Rp (GLv ι x.v)} {e} : SquareIntegrableExponents.HasCentralExponent ρ e ↔ IsCentralExponent ρ e :=
  forall_congr' fun _ => exists_congr fun _ => and_congr_left' LinearMap.ext_iff
theorem ex_eq {ρ : Rp (GLv ι x.v)} (g : ρ.Good) (h : 0 < dm (cl ρ)) (k : IsCentralExponent ρ (Fintype.card ι * t)) : ex (cl ρ) = t :=
  mul_left_cancel₀ (Nat.cast_ne_zero.2 (dm_class_eq_card g ▸ h).ne') (SquareIntegrableExponents.HasCentralExponent.uniq g (centralExponent_iff.2 (centralExponent_ex g h)) (centralExponent_iff.2 k))
theorem ex_tw (h : Cu c) (t) : ex (twistClass c t) = ex c + t := by
  have := (h.tw t).pos
  obtain ⟨n, σ, k, rfl⟩ := id h
  rw [twistClass_cl] at this ⊢
  exact ex_eq (good_tw k.2.1 _) this (by rw [mul_add]; exact (centralExponent_ex k.2.1 h.pos).tw t)
theorem ex_th (h : Cu c) : ex (mirrorClass c) = -ex c := by
  have := h.th.pos
  obtain ⟨n, σ, k, rfl⟩ := id h
  rw [mirrorClass_cl] at this ⊢
  exact ex_eq (good_dual₂ k.2.1) this (by rw [mul_neg]; exact centralExponent_iff.1 (DescendingProductExponents.CE_du_neg (centralExponent_iff.2 (centralExponent_ex k.2.1 h.pos))))
end LocalHarmonicAnalysis.ClassTwistDual
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.ClassTwistDual
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA IsSubquotientOfQuotient
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC IsSeg InD IsSegmentQuotientFamily)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl exists_blocks_refinement emb_le le_of le_iso one_blk sq_iso sum_card exists_sub emb_of BlockInducedRepresentation IsCentralExponent IsGenericRepresentation W1 IsGLWhittakerFunctional)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_eq class_reindex cl_eq_of_rIso iso_of_class_eq₂ good_cl dm cl_out dm_class_eq_card cl_surj Dat ClassProductRelation ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ exists_dat exists_class_embeds_product self_aux forall2_embeds_singleton fam)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {β β' : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} {L M M' A B : List (Cl x)} {φ φ' c d a b : Cl x} {s t K : ℝ}
open LocalHarmonicAnalysis.LinkedSegments (IsGenericClass generic_iff_isGenericClass exists_isGenericClass_subquotient isGenericClass_embedding_unique comp_ne sub_quo)
variable {ψ : AddChar x.K Circle} {k : ℕ}
theorem generic_inv₂ {ρ : Rp (GLv (Fin n) x.v)} : IsGenericRepresentation ψ ρ.π → IsGenericRepresentation ψ⁻¹ ρ.π := fun ⟨_, a, b⟩ =>
  ⟨_, fun e => a (WhittakerTypeLFactors.comp_inj (e.trans (LinearMap.zero_comp _).symm)), WhittakerTypeLFactors.wl_inv_comp_dSign b⟩
theorem genericProduct_th : IsGenericClass ψ φ → IsGenericClass ψ (mirrorClass φ) := by
  rintro ⟨n, ρ, g, rfl, h⟩
  obtain ⟨l, a, b⟩ := generic_inv₂ h
  exact ⟨n, th ρ, good_reidx _ (good_dual₂ g), (cl_rx' _ _).trans (mirrorClass_cl _).symm, l, a, inv_inv ψ ▸ AutomorphicRepresentationsGL.Ld.whittakerFunctional_transposeInverse_iff.2 b⟩
theorem isIrreducibleClass_of_generic : IsGenericClass ψ φ → Gd φ := fun ⟨n, ρ, g, e, _⟩ => ⟨n, ρ, g, e⟩
theorem eq_of_embedsInProduct_of_exponent_lt (ha : ∀ c ∈ sup a, ex c = K) (hb : ∀ c ∈ sup b, ex c < K) (e : ClassEmbedsInProduct φ [a, b]) (e' : ClassEmbedsInProduct φ' [a, b]) : φ = φ' := by
  obtain ⟨Ma, a1, a2, a3⟩ := (isIrreducibleClass_of_dim_pos (e.dim.2 a (by simp))).sup
  obtain ⟨Mb, b1, b2, b3⟩ := (isIrreducibleClass_of_dim_pos (e.dim.2 b (by simp))).sup
  obtain ⟨n, ρ, β, π, g, rfl, d, e⟩ := e
  obtain ⟨m, ρ', β', π', g', rfl, d', -⟩ := id e'
  obtain rfl : m = n := d'.sum.symm.trans d.sum
  have hr : β.r = 2 := by simpa using congrArg List.length d.2
  obtain ⟨β1, σ, d1, e1⟩ := fam d.1 (M := fun i => if i.val = 0 then Ma else Mb) fun i => by
    have := congrArg (·[i.val]?) d.2
    split_ifs with c
    · rw [show cl (π i) = a by obtain rfl : i = Fin.cast hr.symm 0 := Fin.ext c; simpa [hr] using this]; exact a1
    · rw [show cl (π i) = b by obtain rfl : i = Fin.cast hr.symm 1 := Fin.ext (show i.val = 1 by omega); simpa [hr] using this]; exact b1
  have : ∀ i j, Cu (cl (σ i j)) ∧ (i.val = 0 → ex (cl (σ i j)) = K) ∧ (i.val ≠ 0 → ex (cl (σ i j)) < K) := fun i j => by
    have := (d1 i).2 ▸ List.mem_ofFn.2 ⟨j, rfl⟩
    split_ifs at this with c
    · exact ⟨a2 _ this, fun _ => ha _ (a3 ▸ this), fun k => (k c).elim⟩
    · exact ⟨b2 _ this, fun k => (c k).elim, fun _ => hb _ (b3 ▸ this)⟩
  obtain ⟨γ, o, f, R⟩ := exists_blocks_refinement (fun i => monoEquivOfFin (β.B i) rfl) β1
  exact class_eq_of_iso (R.isomorphic_of_embed_induced hr (fun i j => ⟨(d1 i).1 j, (this i j).1.sc⟩) (fun i j => ex (cl (σ i j)))
    (fun i j => centralExponent_ex ((d1 i).1 j) (this i j).1.pos) K (fun i j => (this i j).2) d.1 e1 g g' e (e'.any g' d))
def TM (φ : Cl x) (t : ℝ) : Prop := ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), cl ρ = φ ∧ WhittakerTypeLFactors.SatisfiesTemperedBound ρ t
theorem TM.any {ρ : Rp (GLv ι x.v)} : TM (cl ρ) t → WhittakerTypeLFactors.SatisfiesTemperedBound ρ t := fun ⟨_, _, e, h⟩ μ y ⟨z, p, q⟩ =>
  let ⟨f, k⟩ := cl_eq.1 e; h.rx f μ y ⟨z, p.iso k, q⟩
theorem bd (d : Dat β π L) {lo : ℝ} (h : ∀ a ∈ L, ∃ t, lo ≤ t ∧ TM a t) {c : Fin n} {z}
    (H : WhittakerTypeLFactors.Xp (AutomorphicRepresentationsGL.parabolicProduct β π).π (om n c) z) : ∃ y, lo * c ≤ y ∧ ‖z‖ = qv x.v ^ (-((c * (n - c) : ℝ) / 2 + y)) := by
  obtain ⟨s, y, p, q⟩ := WhittakerTypeLFactors.exponent_of_induced d.1 H
  obtain ⟨e1, e2⟩ := WhittakerTypeLFactors.fundamentalCoweight_form_and_sum (n := n) c.2.le
  refine ⟨_, ?_, by rw [q, e1]; push_cast; rfl⟩
  have := SquareIntegrableExponents.sum_blk (β := β) (x := fun a => om n c (s a)) fun _ => lo
  rw [eq_comm, ← Finset.sum_mul, ← Int.cast_sum, Equiv.sum_comp s, e2] at this
  rw [mul_comm, ← Int.cast_natCast, this]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨t, t1, t2⟩ := h _ (d.mem i)
  refine le_trans ?_ (t2.any _ _ (p i))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right t1 (Int.cast_nonneg (Finset.sum_nonneg fun a _ => by unfold om; split_ifs <;> simp))
theorem irr_of (G : GoodPsi x ψ) (d : Dat β π L) (h : ∀ φ, ClassEmbedsInProduct φ L → IsGenericClass ψ φ) (h' : ∀ φ, IsQuotientOfProduct₂ φ L → IsGenericClass ψ φ) : Irred (BlockInducedRepresentation π) := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 (ind_ne d.1), fun I hI => by_contra fun z => ?_⟩
  obtain ⟨ρ, g1, T, t1, t2, t3⟩ := BernsteinZelevinskyTheory.sub_irr (BernsteinZelevinskyTheory.admissible_IX_of_good d.1) hI (not_or.1 z).1
  obtain ⟨ρ', g2, T', t4, t5, t6⟩ := BernsteinZelevinskyTheory.exists_quo d.1 hI (not_or.1 z).2
  exact comp_ne G d ((generic_iff_isGenericClass g1).2 (h _ ⟨n, ρ, β, π, g1, rfl, d, (emb_of _).2 ⟨T, t1, t2⟩⟩))
    ((generic_iff_isGenericClass g2).2 (h' _ ⟨n, ρ', β, π, g2, rfl, d, BernsteinZelevinskyTheory.quo_of _ t4 t5⟩)) t1 t2 t4 t5 (LinearMap.ext fun y => t6 _ (t3 y))
def IsIrreducibleProduct (L : List (Cl x)) : Prop := ∀ (n : ℕ) (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)), Dat β π L → Irred (BlockInducedRepresentation π)
theorem IsIrreducibleProduct.sq (h : IsIrreducibleProduct L) : ClassSubquotientOfProduct φ L → ClassEmbedsInProduct φ L ∧ IsQuotientOfProduct₂ φ L := by
  rintro ⟨n, ρ, β, π, g, rfl, d, s⟩
  have gi : (AutomorphicRepresentationsGL.parabolicProduct β π).Good := ⟨smooth_induced_rep, h n β π d⟩
  rw [← class_eq_of_iso (sq_iso gi g ((sq_iff _).1 s))]
  exact ⟨⟨n, _, β, π, gi, rfl, d, (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0)).2 ⟨LinearMap.id, fun _ _ _ => rfl, Function.injective_id⟩⟩,
    n, _, β, π, gi, rfl, d, BernsteinZelevinskyTheory.quo_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0) (T := LinearMap.id) (fun _ _ _ => rfl) (by simp)⟩
theorem IsIrreducibleProduct.eq (h : IsIrreducibleProduct L) (a : ClassSubquotientOfProduct φ L) (b : ClassSubquotientOfProduct φ' L) : φ = φ' := by
  obtain ⟨n, ρ, β, π, g, rfl, d, s⟩ := a
  obtain ⟨m, ρ', β', π', g', rfl, d', -⟩ := id b
  obtain rfl : m = n := d'.sum.symm.trans d.sum
  have gi : (AutomorphicRepresentationsGL.parabolicProduct β π).Good := ⟨smooth_induced_rep, h _ β π d⟩
  exact class_eq_of_iso (tr (sy (sq_iso gi g ((sq_iff _).1 s))) (sq_iso gi g' ((sq_iff _).1 (b.any g' d))))
variable (G : GoodPsi x ψ)
include G
theorem IsIrreducibleProduct.gp (h : IsIrreducibleProduct L) (p : ∀ a ∈ L, IsGenericClass ψ a) (a : ClassSubquotientOfProduct φ L) : IsGenericClass ψ φ :=
  let ⟨_, b, c⟩ := exists_isGenericClass_subquotient G a.dim.2 p; h.eq c a ▸ b
theorem tmp (e : ClassEmbedsInProduct φ L) (du : List.Forall₂ IsDualClass₂ L M) {lo lo' : ℝ} (h : ∀ a ∈ L, ∃ t, lo ≤ t ∧ TM a t)
    (h' : ∀ a ∈ M, ∃ t, lo' ≤ t ∧ TM a t) (hl : -1 < lo + lo') : IsGenericClass ψ φ := by
  obtain ⟨n, ρ, β, π, g, rfl, d, e⟩ := e
  obtain ⟨π', d', k⟩ := productDatum_dual d du
  obtain ⟨ρ', g', q, T', t1', t2'⟩ := BernsteinZelevinskyTheory.emb_dual d.1 d'.1 k g e
  obtain ⟨T, t1, t2⟩ := (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 e
  obtain ⟨B, b0, hB⟩ := BernsteinZelevinskyTheory.dual_symm q
  rcases BernsteinZelevinskyTheory.generic G.1 G.2 g'.1 g'.2 g.1 b0 hB with ⟨c, z, z', c1, H, x1, l, l0, l1, l2⟩ | ⟨l, l0, hl⟩
  swap; · exact ⟨_, ρ, g, rfl, l, l0, hl⟩
  obtain ⟨y, y1, n1⟩ := bd d h (SquareIntegrableExponents.Ex.inj ((glD x.v _).exh trivial) g.1 smooth_induced_rep t1 t2 (SquareIntegrableExponents.HasInvariantEigenfunctional.ex x1))
  obtain ⟨y', y1', n2⟩ := bd d' h' (c := c) (z := z') (SquareIntegrableExponents.HasInvariantEigenfunctional.ex ⟨l ∘ₗ T' ∘ₗ Submodule.subtype _, fun z => l0 (LinearMap.ext fun y => by
      obtain ⟨f, hf, rfl⟩ := t1'.ge (Submodule.mem_top (x := y)); exact LinearMap.congr_fun z ⟨f, hf⟩),
    fun u hu f => (congrArg l (t2' u f.1 f.2)).trans (l1 u hu _), fun f => (congrArg l (t2' _ f.1 f.2)).trans (l2 _)⟩)
  have H := congrArg norm H
  have q := residueCard_pos₃ x.v
  rw [norm_mul, n1, n2, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg q.le, ← Real.rpow_add q, Real.rpow_right_inj q (one_lt_residueCard₇ x.v).ne', Nat.cast_mul, Nat.cast_sub c.2] at H
  have c0 : (0 : ℝ) < (c : ℕ) := by exact_mod_cast c1
  push_cast at H
  nlinarith
omit G
def dsc (c : Cl x) (k : ℕ) : List (Cl x) := (List.range (k + 1)).map fun i : ℕ => twistClass c (-i)
theorem tw_cl {m} {σ : Rp (GLv (Fin m) x.v)} {τ : Rp (GLv ι x.v)} (g : σ.Good) (h : Ja.Tw σ τ s) : cl τ = twistClass (cl σ) s :=
  let ⟨_, e, _⟩ := h; (class_eq_of_iso (h.iso (Ja.tw_tw g e s))).trans (by rw [← twistClass_cl, cl_rx'])
include G
theorem seg_cl {m} {σ : Rp (GLv (Fin m) x.v)} {Δ : Rp (GLv (Fin n) x.v)} (h : IsSeg σ k Δ) :
    ClassEmbedsInProduct (cl Δ) (dsc (twistClass (cl σ) (k / 2)) k) ∧ IsQuotientOfProduct₂ (cl Δ) (dsc (twistClass (cl σ) (k / 2)) k).reverse ∧ IsGenericClass ψ (cl Δ) ∧ TM (cl Δ) (ex (cl σ)) := by
  have ds := DescendingProductExponents.descendingSubmodule_of_isSeg h
  have hn := (DescendingProductExponents.seg_dual h).1
  have ce : SquareIntegrableExponents.HasCentralExponent σ (m * ex (cl σ)) := centralExponent_iff.2 (by simpa using centralExponent_ex h.1.2.1 (Cu.pos ⟨_, _, h.1, rfl⟩))
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.1.1.ne'
  refine ⟨?_, ?_, (generic_iff_isGenericClass h.2.1).1 (DescendingProductExponents.qGen x _ _ _ _ _ ψ G h), n, Δ, rfl,
    add_zero (ex (cl σ)) ▸ WhittakerTypeLFactors.of_hc m.cast_nonneg (DescendingProductExponents.harishChandraAdmissibility_of_descendingSubmodule h.1 ce ds (DescendingProductExponents.seg_pos h))⟩
  · obtain ⟨g, γ, τ, a, b⟩ := ds
    have u := (Ja.desc h.1 ce a).un
    have r : γ.r = k + 1 := Nat.eq_of_mul_eq_mul_right h.1.1 (by rw [u.mul, hn, mul_comm])
    refine ⟨n, Δ, γ, τ, g, rfl, ⟨fun i => (a i).1, List.ext_getElem (by simp [dsc, r]) fun i h1 h2 => ?_⟩, b⟩
    simp only [dsc, List.getElem_ofFn, List.getElem_map, List.getElem_range, tw_cl h.1.2.1 (a _), twistClass_twistClass, u.rho]
    congr 1; rw [mul_div_cancel_right₀ _ m0, r]; push_cast; ring
  · obtain ⟨c, g, β, π, r, f, q⟩ := h
    choose f hf using f
    obtain rfl := funext hf
    rw [← induced_twist_zero_eq] at q
    refine ⟨n, Δ, β, _, g, rfl, ⟨fun i => good_tw (good_reidx _ c.2.1) _, List.ext_getElem (by simp [dsc, r]) fun i h1 h2 => ?_⟩, q⟩
    have : i ≤ k := by simpa [dsc, Nat.lt_succ_iff] using h2
    simp only [dsc, List.getElem_ofFn, List.getElem_reverse, List.getElem_map, List.getElem_range, AutomorphicRepresentationsGL.ZelevinskyClassification.rb r, ← twistClass_cl, cl_rx', twistClass_twistClass,
      List.length_map, List.length_range]
    congr 1; rw [Nat.add_sub_cancel, Nat.cast_sub this]; ring
theorem seg_ex (h : Cu c) (k : ℕ) : ∃ φ, ClassEmbedsInProduct φ (dsc c k) ∧ IsQuotientOfProduct₂ φ (dsc c k).reverse ∧ IsGenericClass ψ φ ∧ TM φ (ex c - k / 2) := by
  obtain ⟨m, σ, h', e⟩ := h.tw (-(k / 2))
  obtain ⟨Δ, s⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.seg_ex (k := k) h' rfl
  have := seg_cl G s
  rw [e, twistClass_twistClass, neg_add_cancel, twistClass_zero, ex_tw h] at this
  exact ⟨_, this⟩
omit G
theorem isIrreducibleProduct_cuspidal_pair (C : DescendingProductExponents.CuspIrr) (hc : Cu c) (hd : Cu d) (h1 : twistClass c 1 ≠ d) (h2 : twistClass d 1 ≠ c) : IsIrreducibleProduct [c, d] := fun n β π D => by
  have cu : AllCuspidalClasses [c, d] := by simp [AllCuspidalClasses, hc, hd]
  refine BernsteinZelevinskyTheory.irr_fn.1 (C x n β π (by simpa using congrArg List.length D.2) (fun i => ⟨D.1 i, cusp_of (ProductDatum.sc D cu i)⟩) fun i j e h => ?_)
  have h := cl_eq.2 ⟨e, h⟩
  have ne : ∀ {c : Cl x}, Cu c → twistClass c 1 ≠ c := fun hc e => by simpa [e] using ex_tw hc 1
  rw [← Complex.ofReal_one, ← twistClass_cl] at h
  have p := D.mem i; have q := D.mem j
  simp only [List.mem_cons, List.not_mem_nil, or_false] at p q
  rcases p with p | p <;> rcases q with q | q <;> rw [p, q] at h
  exacts [ne hc h, h1 h, h2 h, ne hd h]
def GKg : Prop := ∀ (x : Pt) (n : ℕ) (ρ ρ' : Rp (GLv (Fin n) x.v)) ψ, GoodPsi x ψ → ρ.Good → ρ'.Good → IsDual ρ ρ' →
  IsGenericRepresentation ψ ρ.π → IsGenericRepresentation ψ⁻¹ ρ'.π → AutomorphicRepresentationsGL.IsIsomorphicRep (th ρ) ρ'
include G
theorem comm (C : DescendingProductExponents.CuspIrr) (K : GKg) (hc : Cu c) (hd : Cu d) (h1 : twistClass c 1 ≠ d) (h2 : twistClass d 1 ≠ c) (e : ClassEmbedsInProduct φ [c, d]) : ClassEmbedsInProduct φ [d, c] := by
  have i := isIrreducibleProduct_cuspidal_pair C hc hd h1 h2
  have i' := isIrreducibleProduct_cuspidal_pair C hc.th hd.th (fun z => h2 (by
      have := congrArg mirrorClass z; rw [mirrorClass_twistClass, mirrorClass_mirrorClass, mirrorClass_mirrorClass] at this; rw [← this, twistClass_twistClass]; simp [twistClass_zero])) fun z => h1 (by
      have := congrArg mirrorClass z; rw [mirrorClass_twistClass, mirrorClass_mirrorClass, mirrorClass_mirrorClass] at this; rw [← this, twistClass_twistClass]; simp [twistClass_zero])
  obtain ⟨φ', du⟩ := (ProductRelation.gd e).du
  have e' := IsQuotientOfProduct.du (.cons hc.du (.cons hd.du .nil)) du (i.sq e.sq).2
  have g := i.gp G (by simp [LinkedSegments.Cu.gp G hc, LinkedSegments.Cu.gp G hd]) e.sq
  have g' := i'.gp G (by simp [LinkedSegments.Cu.gp G hc.th, LinkedSegments.Cu.gp G hd.th]) e'.sq
  obtain ⟨n, ρ, ρ', a, b, rfl, rfl, q⟩ := du
  have := class_eq_of_iso (K x n ρ ρ' ψ G a b q ((generic_iff_isGenericClass a).2 g) (generic_inv₂ ((generic_iff_isGenericClass b).2 g')))
  have e2 := EmbedsInProduct.th e'
  rw [← this, th, cl_rx', ← mirrorClass_cl, mirrorClass_mirrorClass] at e2
  simpa [mirrorClass_mirrorClass] using e2
end LocalHarmonicAnalysis.ClassTwistDual
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.ClassTwistDual
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA IsSubquotientOfQuotient
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC IsSeg InD IsSegmentQuotientFamily)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl exists_blocks_refinement emb_le le_of le_iso one_blk sq_iso sum_card exists_sub emb_of BlockInducedRepresentation IsCentralExponent IsGenericRepresentation W1 IsGLWhittakerFunctional)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_eq class_reindex cl_eq_of_rIso iso_of_class_eq₂ good_cl dm cl_out dm_class_eq_card cl_surj Dat ClassProductRelation ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ exists_dat exists_class_embeds_product self_aux forall2_embeds_singleton fam)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {β β' : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} {L M M' A B : List (Cl x)} {φ φ' c d a b : Cl x} {s t K : ℝ}
open LocalHarmonicAnalysis.LinkedSegments (IsGenericClass generic_iff_isGenericClass exists_isGenericClass_subquotient isGenericClass_embedding_unique comp_ne sub_quo)
variable {ψ : AddChar x.K Circle} {k : ℕ}
theorem dsc_zero_eq_singleton (c : Cl x) : dsc c 0 = [c] := by simp [dsc, twistClass_zero]
theorem dsc_succ_eq_cons (c : Cl x) (k) : dsc c (k + 1) = c :: dsc (twistClass c (-1)) k := by
  rw [dsc, List.range_succ_eq_map]
  simp only [dsc, List.map_cons, List.map_map, Nat.cast_zero, neg_zero, twistClass_zero, twistClass_twistClass]
  exact congrArg _ (List.map_congr_left fun i _ => by simp only [Function.comp]; congr 1; push_cast; ring)
theorem dsc_succ_eq_append (c : Cl x) (k) : dsc c (k + 1) = dsc c k ++ [twistClass c (-(k + 1))] := by
  rw [dsc, List.range_succ]; simp [dsc]
theorem ex_sorted (l : List (Cl x)) : ∃ l', l.Perm l' ∧ l'.Pairwise fun a b => ex b ≤ ex a := by
  classical
  refine ⟨l.mergeSort fun a b => ex b ≤ ex a, (List.mergeSort_perm _ _).symm, (List.pairwise_mergeSort (fun a b c h k => ?_) (fun a b => ?_) l).imp (by simp)⟩
  · simp only [decide_eq_true_eq] at *; exact k.trans h
  · simpa using le_total _ _
def IsGenericOrDualGeneric (ψ : AddChar x.K Circle) (φ : Cl x) : Prop := IsGenericClass ψ φ ∨ ∃ φ', IsDualClass₂ φ φ' ∧ IsGenericClass ψ φ'
theorem IsGenericOrDualGeneric.gd : IsGenericOrDualGeneric ψ φ → Gd φ := fun h => h.elim isIrreducibleClass_of_generic fun ⟨_, ⟨n, ρ, _, g, _, e, _⟩, _⟩ => ⟨n, ρ, g, e⟩
theorem sup_ne (h : 0 < dm φ) : sup φ ≠ 0 := fun z => by
  obtain ⟨M, a, -, e⟩ := (isIrreducibleClass_of_dim_pos h).sup
  obtain rfl : M = [] := by simpa [z] using e.symm
  simpa [a.dim.1] using h
theorem embedsInProduct_append_group (e : ClassEmbedsInProduct φ (A ++ B)) (hA : A ≠ []) (hB : B ≠ []) : ∃ a b, ClassSubquotientOfProduct a A ∧ ClassSubquotientOfProduct b B ∧ ClassEmbedsInProduct φ [a, b] := by
  obtain ⟨a, p, q⟩ := LinkedSegments.ClassEmbedsInProduct.grp (φ := φ) (A := []) (M := A) (B := B) (by simpa using e) hA
  obtain ⟨b, p', q'⟩ := LinkedSegments.ClassEmbedsInProduct.grp (φ := φ) (A := [a]) (M := B) (B := []) (by simpa using q) hB
  exact ⟨a, b, p, p', q'⟩
structure RankOneResults (x : Pt) (ψ : AddChar x.K Circle) : Prop where
  G : GoodPsi x ψ
  C : DescendingProductExponents.CuspIrr
  K : GKg
variable (H : RankOneResults x ψ)
include H
theorem IsGenericOrDualGeneric.her (e : ClassEmbedsInProduct φ L) : IsGenericOrDualGeneric ψ φ → ∀ a ∈ L, IsGenericOrDualGeneric ψ a := by
  rintro (h | ⟨φ', d, h⟩) a ha
  · exact .inl (e.sq.gp H.G h a ha)
  · obtain ⟨M, k⟩ := exists_forall2_isDualClass e.dim.2
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    exact .inr ⟨_, k.get i.2 (k.length_eq ▸ i.2), (EmbedsInProduct.du k d e).sq.gp H.G h _ (List.get_mem _ _)⟩
theorem embedsInProduct_swap_cuspidal_pair (hc : Cu c) (hd : Cu d) (l : ex d ≤ ex c) (e : ClassEmbedsInProduct φ [d, c]) (p : IsGenericOrDualGeneric ψ φ) : ClassEmbedsInProduct φ [c, d] := by
  by_cases h1 : twistClass d 1 = c
  swap; · exact comm H.G H.C H.K hd hc h1 (fun z => by have := ex_tw hc 1; rw [z] at this; linarith) e
  rcases p with p | ⟨φ', du, p⟩
  · obtain ⟨Q, a, b, g, -⟩ := seg_ex H.G hc 1
    rw [dsc_succ_eq_cons, dsc_zero_eq_singleton, ← h1, twistClass_twistClass, add_neg_cancel, twistClass_zero, h1] at a b
    exact sub_quo H.G b e p g ▸ a
  · obtain ⟨Q, a, b, g, -⟩ := seg_ex H.G hd.th 1
    rw [dsc_succ_eq_cons, dsc_zero_eq_singleton, ← mirrorClass_twistClass, h1] at a b
    rw [sub_quo H.G (EmbedsInProduct.du (.cons hd.du (.cons hc.du .nil)) du e) a g p] at b
    exact IsQuotientOfProduct.du (.cons hc.du.symm (.cons hd.du.symm .nil)) du.symm b
variable (p : IsGenericOrDualGeneric ψ φ)
include p
theorem swap (hc : Cu c) (hd : Cu d) (l : ex d ≤ ex c) (e : ClassEmbedsInProduct φ (A ++ d :: c :: B)) : ClassEmbedsInProduct φ (A ++ c :: d :: B) := by
  obtain ⟨α, s1, s2⟩ := LinkedSegments.ClassEmbedsInProduct.grp (φ := φ) (A := A) (B := B) (M := [d, c]) (by simpa using e) (by simp)
  obtain ⟨M, a, -, b⟩ := (ProductRelation.gd s1).sup
  suffices k : ClassEmbedsInProduct α [c, d] by simpa using s2.ins k
  rw [sup_eq s1 (by simp [AllCuspidalClasses, hc, hd])] at b
  rcases List.perm_pair.1 (Multiset.coe_eq_coe.1 b).symm with rfl | rfl
  exacts [embedsInProduct_swap_cuspidal_pair H hc hd l a (p.her H s2 α (by simp)), a]
theorem move {u w : List (Cl x)} (hc : Cu c) (h : ∀ d ∈ u, Cu d ∧ ex d ≤ ex c) : ∀ A, ClassEmbedsInProduct φ (A ++ (u ++ c :: w)) → ClassEmbedsInProduct φ (A ++ c :: (u ++ w)) := by
  induction u with
  | nil => exact fun _ => id
  | cons d u ih =>
    intro A e
    exact swap H p hc (h d (by simp)).1 (h d (by simp)).2 (by
      simpa using ih (fun d hd => h d (by simp [hd])) (A ++ [d]) (by simpa using e))
theorem sort {l' : List (Cl x)} (h : l'.Pairwise fun a b => ex b ≤ ex a) : ∀ A l, AllCuspidalClasses l → l.Perm l' → ClassEmbedsInProduct φ (A ++ l) → ClassEmbedsInProduct φ (A ++ l') := by
  induction l' with
  | nil => intro A l _ p; rw [p.eq_nil]; exact id
  | cons c t ih =>
    intro A l c0 q e
    obtain ⟨u, w, rfl⟩ := List.append_of_mem (q.mem_iff.2 List.mem_cons_self)
    have := move H p (c0 c (by simp)) (fun d hd => ⟨c0 d (by simp [hd]), by
      rcases List.mem_cons.1 (q.mem_iff.1 (List.mem_append_left _ hd)) with rfl | k
      exacts [le_rfl, (List.pairwise_cons.1 h).1 d k]⟩) A e
    simpa using ih (List.pairwise_cons.1 h).2 (A ++ [c]) (u ++ w) (fun d hd => c0 d (by grind))
      (List.perm_middle.symm.trans q).cons_inv (by simpa using this)
theorem embedsInProduct_sort (h : L.Pairwise fun a b => ex b ≤ ex a) (e : sup φ = L) : ClassEmbedsInProduct φ L :=
  let ⟨M, a, b, c⟩ := p.gd.sup; sort H p h [] M b (Multiset.coe_eq_coe.1 (c.symm.trans e)) a
omit p
theorem gu (g : IsGenericClass ψ φ) (g' : IsGenericClass ψ φ') (e : sup φ = sup φ') : φ = φ' := by
  obtain ⟨M, -, -, c⟩ := (isIrreducibleClass_of_generic g).sup
  obtain ⟨l, a, b⟩ := ex_sorted M
  have c := c.trans (Multiset.coe_eq_coe.2 a)
  exact isGenericClass_embedding_unique H.G (embedsInProduct_sort H (.inl g) b c) (embedsInProduct_sort H (.inl g') b (e ▸ c)) g g'
theorem top (e : ClassEmbedsInProduct φ [a, b]) (ga : IsGenericClass ψ a) (gb : IsGenericClass ψ b) (ha : ∀ c ∈ sup a, ex c = K) (hb : ∀ c ∈ sup b, ex c < K) : IsGenericClass ψ φ := by
  obtain ⟨G, g, s⟩ := exists_isGenericClass_subquotient H.G e.dim.2 (by simp [ga, gb])
  obtain ⟨Ma, -, a2, a3⟩ := (isIrreducibleClass_of_generic ga).sup
  obtain ⟨M, -, b2, b3⟩ := (isIrreducibleClass_of_generic gb).sup
  obtain ⟨Mb, p, q⟩ := ex_sorted M
  have b3 := b3.trans (Multiset.coe_eq_coe.2 p)
  have := embedsInProduct_sort H (.inl g) (L := Ma ++ Mb) (List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun u hu w hw => by
    rw [ha u (a3 ▸ hu), ha w (a3 ▸ hw)], q, fun u hu w hw => by rw [ha u (a3 ▸ hu)]; exact (hb w (b3 ▸ hw)).le⟩)
    (by rw [SubquotientOfProduct.supp s]; simp [a3, b3])
  obtain ⟨a', b', s1, s2, s3⟩ := embedsInProduct_append_group this (fun z => sup_ne (e.dim.2 a (by simp)) (by simp [a3, z]))
    fun z => sup_ne (e.dim.2 b (by simp)) (by simp [b3, z])
  obtain rfl := gu H (s3.sq.gp H.G g a' (by simp)) ga ((sup_eq s1 a2).trans a3.symm)
  obtain rfl := gu H (s3.sq.gp H.G g b' (by simp)) gb ((sup_eq s2 fun c h => b2 c (p.mem_iff.2 h)).trans b3.symm)
  exact eq_of_embedsInProduct_of_exponent_lt ha hb e s3 ▸ g
theorem TM_ex_of_cu (h : Cu c) : TM c (ex c) := by
  obtain ⟨φ, a, -, -, b⟩ := seg_ex H.G h 0
  rw [dsc_zero_eq_singleton] at a
  simpa [(self_aux h.pos).2 _ a.sq] using b
theorem genericProduct_pts (c : AllCuspidalClasses L) (h : ∀ c ∈ L, ex c = K) (e : ClassEmbedsInProduct φ L) : IsGenericClass ψ φ :=
  tmp H.G e (forall2_DU_map_thc c) (lo := K) (lo' := -K) (fun a ha => ⟨_, (h a ha).ge, TM_ex_of_cu H (c a ha)⟩)
    (List.forall_mem_map.2 fun a ha => ⟨_, by rw [ex_th (c a ha), h a ha], TM_ex_of_cu H (c a ha).th⟩) (by simp)
theorem GP_of_PG (N : ℕ) : ∀ φ, Multiset.card (sup φ) = N → IsGenericOrDualGeneric ψ φ → IsGenericClass ψ φ := by
  classical
  induction N using Nat.strong_induction_on with | h N ih =>
  rintro φ rfl p
  obtain ⟨M, e, c, s⟩ := p.gd.sup
  by_cases z : M = []
  · exact genericProduct_pts H (K := 0) c (by simp [z]) e
  obtain ⟨m, m1, m2⟩ := M.toFinset.exists_max_image ex (by simpa using z)
  obtain ⟨B, q1, q2⟩ := ex_sorted (M.filter fun a => !decide (ex a = ex m))
  have hA : ∀ a ∈ M.filter fun a => decide (ex a = ex m), Cu a ∧ ex a = ex m := fun a h => by
    simp at h; exact ⟨c a h.1, h.2⟩
  have hB : ∀ a ∈ B, Cu a ∧ ex a < ex m := fun a h => by
    have := q1.mem_iff.2 h; simp at this; exact ⟨c a this.1, (m2 a (by simp [this.1])).lt_of_ne this.2⟩
  have s' : sup φ = ↑(M.filter (fun a => decide (ex a = ex m)) ++ B) :=
    s.trans (Multiset.coe_eq_coe.2 ((List.filter_append_perm _ M).symm.trans (q1.append_left _)))
  have hm : m ∈ M.filter fun a => decide (ex a = ex m) := by simpa using m1
  generalize M.filter (fun a => decide (ex a = ex m)) = A at *
  have e' := embedsInProduct_sort H p (List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun u hu w hw => by
    rw [(hA u hu).2, (hA w hw).2], q2, fun u hu w hw => by rw [(hA u hu).2]; exact (hB w hw).2.le⟩) s'
  by_cases z' : B = []
  · exact genericProduct_pts H (fun a h => (hA a h).1) (fun a h => (hA a h).2) (by simpa [z'] using e')
  obtain ⟨a, b, s1, s2, s3⟩ := embedsInProduct_append_group e' (List.ne_nil_of_mem hm) z'
  have ea := sup_eq s1 fun a h => (hA a h).1
  have eb := sup_eq s2 fun a h => (hB a h).1
  have := List.length_pos_iff.2 z'; have := List.length_pos_of_mem hm
  exact top H s3 (ih _ (by simp [s', ea]; omega) a rfl (p.her H s3 a (by simp))) (ih _ (by simp [s', eb]; omega) b rfl (p.her H s3 b (by simp)))
    (fun u h => (hA u (by simpa [ea] using h)).2) fun u h => (hB u (by simpa [eb] using h)).2
theorem IsDualClass₂.gp (d : IsDualClass₂ φ φ') (g : IsGenericClass ψ φ) : IsGenericClass ψ φ' := GP_of_PG H _ _ rfl (.inr ⟨_, d.symm, g⟩)
theorem DU_thc_of_GP (g : IsGenericClass ψ φ) : IsDualClass₂ φ (mirrorClass φ) :=
  let ⟨_, d⟩ := (isIrreducibleClass_of_generic g).du; gu H (d.gp H g) (genericProduct_th g) (d.sup.trans (sup_th (isIrreducibleClass_of_generic g)).symm) ▸ d
end LocalHarmonicAnalysis.ClassTwistDual
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.ClassTwistDual
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA IsSubquotientOfQuotient
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC IsSeg InD IsSegmentQuotientFamily)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl exists_blocks_refinement emb_le le_of le_iso one_blk sq_iso sum_card exists_sub emb_of BlockInducedRepresentation IsCentralExponent IsGenericRepresentation W1 IsGLWhittakerFunctional)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_eq class_reindex cl_eq_of_rIso iso_of_class_eq₂ good_cl dm cl_out dm_class_eq_card cl_surj Dat ClassProductRelation ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ exists_dat exists_class_embeds_product self_aux forall2_embeds_singleton fam)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {β β' : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} {L M M' A B : List (Cl x)} {φ φ' c d a b : Cl x} {s t K : ℝ}
open LocalHarmonicAnalysis.LinkedSegments (IsGenericClass generic_iff_isGenericClass exists_isGenericClass_subquotient isGenericClass_embedding_unique comp_ne sub_quo)
variable {ψ : AddChar x.K Circle} {k N : ℕ}
abbrev Sg (x : Pt) := Cl x × ℕ
variable {p q r : Sg x} {l T R : List (Sg x)}
def Q (ψ : AddChar x.K Circle) (p : Sg x) : Cl x := @Classical.epsilon _ ⟨p.1⟩ fun φ => ClassEmbedsInProduct φ (dsc p.1 p.2) ∧ IsGenericClass ψ φ ∧ TM φ (ex p.1 - p.2 / 2)
def mi (p : Sg x) : Sg x := (mirrorClass (twistClass p.1 (-p.2)), p.2)
def SegmentPrecedes₂ (p q : Sg x) : Prop := ∃ m : ℕ, 1 ≤ m ∧ m ≤ q.2 + 1 ∧ q.2 < m + p.2 ∧ p.1 = twistClass q.1 (-m)
def Un (p q : Sg x) : Prop := ¬ SegmentPrecedes₂ p q ∧ ¬ SegmentPrecedes₂ q p
def IsUnlinkedSegmentList (l : List (Sg x)) : Prop := (∀ p ∈ l, Cu p.1) ∧ l.Pairwise Un
def sz (l : List (Sg x)) : ℕ := (l.map Prod.snd).sum + l.length
def AllSubmodulesGeneric (ψ : AddChar x.K Circle) (l : List (Sg x)) : Prop := ∀ φ, ClassEmbedsInProduct φ (l.map (Q ψ)) → IsGenericClass ψ φ
def UnlinkedBoundedSizeProperty (ψ : AddChar x.K Circle) (N : ℕ) : Prop := ∀ l : List (Sg x), IsUnlinkedSegmentList l → sz l ≤ N → AllSubmodulesGeneric ψ l
def tl (p : Sg x) : List (Sg x) := match p.2 with
  | 0 => []
  | k + 1 => [(twistClass p.1 (-1), k)]
theorem Un.symm (h : Un p q) : Un q p := ⟨h.2, h.1⟩
theorem mem_dsc_iff : a ∈ dsc c k ↔ ∃ i : ℕ, i ≤ k ∧ a = twistClass c (-i) := by simp [dsc, Nat.lt_succ_iff, eq_comm]
theorem cus_dsc (h : Cu c) : AllCuspidalClasses (dsc c k) := fun a ha => let ⟨i, _, e⟩ := mem_dsc_iff.1 ha; e ▸ h.tw _
theorem SegmentPrecedes₂.lt (h : Cu q.1) : SegmentPrecedes₂ p q → ex p.1 + 1 ≤ ex q.1 := fun ⟨m, a, _, _, e⟩ => by
  have : (1 : ℝ) ≤ m := by exact_mod_cast a
  rw [e, ex_tw h]; linarith
theorem unlinked_of_exponent_eq (h : Cu p.1) (h' : Cu q.1) (e : ex p.1 = ex q.1) : Un p q :=
  ⟨fun k => by have := k.lt h'; linarith, fun k => by have := k.lt h; linarith⟩
theorem cu_mi (h : Cu p.1) : Cu (mi p).1 := (h.tw _).th
theorem exponent_mirror_segment (h : Cu p.1) : ex (mi p).1 = p.2 - ex p.1 := by rw [mi, ex_th (h.tw _), ex_tw h]; ring
theorem pr_of_pr_mi : SegmentPrecedes₂ (mi p) (mi q) → SegmentPrecedes₂ q p := fun ⟨m, a, b, c, e⟩ => by
  simp only [mi] at b c e
  refine ⟨m + p.2 - q.2, by omega, by omega, by omega, ?_⟩
  have := congrArg (fun z => twistClass (mirrorClass z) (q.2 - m)) e
  simp only [mirrorClass_twistClass, mirrorClass_mirrorClass, twistClass_twistClass, neg_neg] at this
  rw [Nat.cast_sub c.le, ← twistClass_zero q.1]
  push_cast
  convert this.symm using 2 <;> ring
theorem Un.mi (h : Un p q) : Un (mi p) (mi q) := ⟨fun k => h.2 (pr_of_pr_mi k), fun k => h.1 (pr_of_pr_mi k)⟩
theorem IsUnlinkedSegmentList.mi (h : IsUnlinkedSegmentList l) : IsUnlinkedSegmentList (l.map mi) := ⟨List.forall_mem_map.2 fun p hp => cu_mi (h.1 p hp), List.pairwise_map.2 (h.2.imp Un.mi)⟩
theorem size_map_mirror_segments : sz (l.map mi) = sz l := by simp [sz, mi, Function.comp_def]
theorem map_thc_dsc (c : Cl x) (k : ℕ) : (dsc c k).map mirrorClass = (dsc (mirrorClass (twistClass c (-k))) k).reverse :=
  List.ext_getElem (by simp [dsc]) fun i h1 h2 => by
    have : i ≤ k := by simpa [dsc, Nat.lt_succ_iff] using h2
    simp only [dsc, List.getElem_reverse, List.getElem_map, List.getElem_range, mirrorClass_twistClass, twistClass_twistClass, List.length_map, List.length_range]
    congr 1; rw [Nat.add_sub_cancel, Nat.cast_sub this]; ring
theorem un_of_mem_tl (hp : Cu p.1) (hr : Cu r.1) (h : Un p r) (e : ex r.1 < ex p.1) : ∀ t ∈ tl p, Un t r := by
  obtain ⟨c, _ | k⟩ := p
  · simp [tl]
  simp only [tl, List.mem_singleton, forall_eq]
  refine ⟨fun k => ?_, fun ⟨m, a, b, c, e⟩ => h.2 ⟨m + 1, by omega, by simp at b ⊢; omega, by simp at c ⊢; omega, ?_⟩⟩
  · have := k.lt hr; rw [ex_tw hp] at this; simp at e; linarith
  · rw [e, twistClass_twistClass]; congr 1; push_cast; ring
theorem isCuspidalClass_exponent_of_mem_tail (hp : Cu p.1) : ∀ t ∈ tl p, Cu t.1 ∧ ex t.1 = ex p.1 - 1 := by
  obtain ⟨c, _ | k⟩ := p
  · simp [tl]
  simp only [tl, List.mem_singleton, forall_eq]
  exact ⟨hp.tw _, ex_tw hp _⟩
theorem size_flatMap_tail_add_length (T : List (Sg x)) : sz (T.flatMap tl) + T.length = sz T := by
  induction T with
  | nil => rfl
  | cons p T ih => obtain ⟨c, _ | k⟩ := p <;> simp [sz, tl] at ih ⊢ <;> omega
theorem sz_app : sz (T ++ R) = sz T + sz R := by simp [sz]; omega
variable (H : RankOneResults x ψ)
include H
theorem segmentClass_spec (h : Cu p.1) : ClassEmbedsInProduct (Q ψ p) (dsc p.1 p.2) ∧ IsGenericClass ψ (Q ψ p) ∧ TM (Q ψ p) (ex p.1 - p.2 / 2) :=
  Classical.epsilon_spec (p := fun φ => ClassEmbedsInProduct φ (dsc p.1 p.2) ∧ IsGenericClass ψ φ ∧ TM φ (ex p.1 - p.2 / 2))
    (let ⟨φ, a, _, b⟩ := seg_ex H.G h p.2; ⟨φ, a, b⟩)
theorem Q_sup (h : Cu p.1) : sup (Q ψ p) = dsc p.1 p.2 := sup_eq (segmentClass_spec H h).1.sq (cus_dsc h)
theorem Q_eq (h : Cu p.1) (g : IsGenericClass ψ φ) (e : sup φ = dsc p.1 p.2) : φ = Q ψ p := gu H g (segmentClass_spec H h).2.1 (e.trans (Q_sup H h).symm)
theorem Q_pos (h : Cu p.1) : 0 < dm (Q ψ p) := by
  have := (segmentClass_spec H h).1.dim
  rw [this.1]
  exact (h.tw (-(0 : ℕ))).pos.trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem (mem_dsc_iff.2 ⟨0, by simp, rfl⟩)))
theorem Q_zero (h : Cu c) : Q ψ (c, 0) = c := (Q_eq H (p := (c, 0)) h (LinkedSegments.Cu.gp H.G h) (by rw [h.sup, dsc_zero_eq_singleton]; rfl)).symm
theorem Q_split (h : Cu p.1) : ClassEmbedsInProduct (Q ψ p) (p.1 :: (tl p).map (Q ψ)) := by
  obtain ⟨c, _ | k⟩ := p
  · simpa [tl, dsc_zero_eq_singleton] using (segmentClass_spec H h).1
  have e := (segmentClass_spec H h).1
  rw [dsc_succ_eq_cons] at e
  obtain ⟨b, s1, s2⟩ := LinkedSegments.ClassEmbedsInProduct.grp (A := [c]) (B := []) (by simpa using e) (show dsc (twistClass c (-1)) k ≠ [] by simp [dsc])
  rwa [Q_eq H (p := (twistClass c (-1), k)) (h.tw _) (s2.sq.gp H.G (segmentClass_spec H h).2.1 b (by simp)) (sup_eq s1 (cus_dsc (h.tw _)))] at s2
theorem segmentClass_mirror (h : Cu p.1) : mirrorClass (Q ψ p) = Q ψ (mi p) := Q_eq H (cu_mi h) (genericProduct_th (segmentClass_spec H h).2.1) (by
  rw [sup_th (isIrreducibleClass_of_generic (segmentClass_spec H h).2.1), Q_sup H h, Multiset.map_coe, map_thc_dsc, Multiset.coe_reverse]; rfl)
theorem isDualClass_segmentClass_mirror (h : ∀ p ∈ l, Cu p.1) : List.Forall₂ IsDualClass₂ (l.map (Q ψ)) ((l.map mi).map (Q ψ)) := by
  rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun p hp => by rw [Function.comp, ← segmentClass_mirror H (h p hp)]; exact DU_thc_of_GP H (segmentClass_spec H (h p hp)).2.1
theorem segment_quotients_generic (h : ∀ p ∈ l, Cu p.1) : ∀ a ∈ l.map (Q ψ), IsGenericClass ψ a := List.forall_mem_map.2 fun p hp => (segmentClass_spec H (h p hp)).2.1
theorem mirror (hp : Cu p.1) (hq : Cu q.1) (h : AllSubmodulesGeneric ψ [mi q, mi p]) : AllSubmodulesGeneric ψ [p, q] := fun φ e =>
  mirrorClass_mirrorClass φ ▸ genericProduct_th (h _ (by simpa [segmentClass_mirror H hp, segmentClass_mirror H hq] using EmbedsInProduct.th e))
theorem close (hp : Cu p.1) (hq : Cu q.1) (h : |(ex p.1 - p.2 / 2) - (ex q.1 - q.2 / 2)| < 1) : AllSubmodulesGeneric ψ [p, q] := fun φ e => by
  have tm : ∀ {p : Sg x}, Cu p.1 → TM (Q ψ (mi p)) (-(ex p.1 - p.2 / 2)) := fun hp => by
    convert (segmentClass_spec H (cu_mi hp)).2.2 using 1; rw [exponent_mirror_segment hp, mi]; ring
  refine tmp H.G e (isDualClass_segmentClass_mirror H (by simp [hp, hq])) (lo := min (ex p.1 - p.2 / 2) (ex q.1 - q.2 / 2))
    (lo' := min (-(ex p.1 - p.2 / 2)) (-(ex q.1 - q.2 / 2))) ?_ ?_ ?_
  · simp only [List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨⟨_, min_le_left _ _, (segmentClass_spec H hp).2.2⟩, ⟨_, min_le_right _ _, (segmentClass_spec H hq).2.2⟩, by simp⟩
  · simp only [List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨⟨_, min_le_left _ _, tm hp⟩, ⟨_, min_le_right _ _, tm hq⟩, by simp⟩
  · rw [abs_lt] at h
    rcases min_cases (ex p.1 - p.2 / 2) (ex q.1 - q.2 / 2) with a | a <;>
      rcases min_cases (-(ex p.1 - p.2 / 2)) (-(ex q.1 - q.2 / 2)) with b | b <;> linarith [a.1, b.1]
variable (hN : UnlinkedBoundedSizeProperty ψ N)
include hN
theorem ir (o : IsUnlinkedSegmentList l) (z : sz l ≤ N) : IsIrreducibleProduct (l.map (Q ψ)) := fun n β π d => irr_of H.G d (hN l o z) fun φ e =>
  let ⟨_, du⟩ := (ProductRelation.gd e).du; du.symm.gp H (hN _ o.mi (size_map_mirror_segments.trans_le z) _ (IsQuotientOfProduct.du (isDualClass_segmentClass_mirror H o.1) du e))
theorem generic_of_subquotient_unlinked (o : IsUnlinkedSegmentList l) (z : sz l ≤ N) : ClassSubquotientOfProduct φ (l.map (Q ψ)) → IsGenericClass ψ φ := (ir H hN o z).gp H.G (segment_quotients_generic H o.1)
omit H hN in
def IsUnlinkedPairBounded (N : ℕ) (p q : Sg x) : Prop := Cu p.1 ∧ Cu q.1 ∧ Un p q ∧ p.2 + q.2 + 2 ≤ N
theorem sw (h : IsUnlinkedPairBounded N p q) (e : ClassEmbedsInProduct φ (A ++ Q ψ p :: Q ψ q :: B)) : ClassEmbedsInProduct φ (A ++ Q ψ q :: Q ψ p :: B) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨α, s1, s2⟩ := LinkedSegments.ClassEmbedsInProduct.grp (φ := φ) (A := A) (B := B) (M := [p, q].map (Q ψ)) (by simpa using e) (by simp)
  obtain ⟨α', k⟩ := exists_class_embeds_product (L := [q, p].map (Q ψ)) (by simp [Q_pos H h1, Q_pos H h2])
  obtain rfl := gu H (generic_of_subquotient_unlinked H hN ⟨by simp [h1, h2], by simp [h3]⟩ (by simp [sz]; omega) s1)
    (hN _ ⟨by simp [h1, h2], by simp [h3.symm]⟩ (by simp [sz]; omega) _ k) (by simp [SubquotientOfProduct.supp s1, SubquotientOfProduct.supp k.sq, add_comm])
  simpa using s2.ins k
theorem embeds_of_perm_of_pairwise_unlinked {l'} (h : l.Perm l') : l.Pairwise (IsUnlinkedPairBounded N) → ∀ A, ClassEmbedsInProduct φ (A ++ l.map (Q ψ)) → ClassEmbedsInProduct φ (A ++ l'.map (Q ψ)) := by
  induction h with
  | nil => exact fun _ _ => id
  | cons a _ ih => exact fun c A e => by simpa using ih (List.pairwise_cons.1 c).2 (A ++ [Q ψ a]) (by simpa using e)
  | swap a b l => exact fun c A e => sw H hN ((List.pairwise_cons.1 c).1 a (by simp)) e
  | trans a b ih ih' => exact fun c A e => ih' ((a.pairwise_iff fun h => ⟨h.2.1, h.1, h.2.2.1.symm, by have := h.2.2.2; omega⟩).1 c) A (ih c A e)
theorem mv {P : List (Cl x)} (h : ∀ c ∈ P, IsUnlinkedPairBounded N p (c, 0)) : ∀ A, ClassEmbedsInProduct φ (A ++ Q ψ p :: (P ++ B)) → ClassEmbedsInProduct φ (A ++ P ++ Q ψ p :: B) := by
  induction P with
  | nil => simp
  | cons c P ih =>
    intro A e
    have k := h c (by simp)
    have := sw H hN k (A := A) (B := P ++ B) (φ := φ) (by rwa [Q_zero H k.2.1])
    rw [Q_zero H k.2.1] at this
    simpa using ih (fun c hc => h c (by simp [hc])) (A ++ [c]) (by simpa using this)
theorem extract (h : ∀ p ∈ T, Cu p.1 ∧ ex p.1 = K) (z : T.Pairwise fun p _ => p.2 + 2 ≤ N) : ∀ A, ClassEmbedsInProduct φ (A ++ (T.map (Q ψ) ++ B)) →
    ∃ P : List (Cl x), (∀ c ∈ P, Cu c ∧ ex c = K) ∧ P.length = T.length ∧ ClassEmbedsInProduct φ (A ++ P ++ ((T.flatMap tl).map (Q ψ) ++ B)) := by
  induction T with
  | nil => exact fun A e => ⟨[], by simp, rfl, by simpa using e⟩
  | cons p T ih =>
    intro A e
    have hp := h p (by simp)
    obtain ⟨P, a, b, c⟩ := ih (fun p hp => h p (by simp [hp])) (List.pairwise_cons.1 z).2 (A ++ [Q ψ p]) (by simpa using e)
    have := mv H hN (p := p) (P := P) (φ := φ) (fun c hc => ⟨hp.1, (a c hc).1, unlinked_of_exponent_eq hp.1 (a c hc).1 (hp.2.trans (a c hc).2.symm), by
      obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (b ▸ List.length_pos_of_mem hc)
      exact (List.pairwise_cons.1 z).1 t ht⟩) A (by simpa using c)
    exact ⟨P ++ [p.1], List.forall_mem_append.2 ⟨a, by simpa using hp⟩, by simp [b], by simpa using this.ins (Q_split H hp.1)⟩
theorem finish {P : List (Cl x)} (h : ∀ c ∈ P, Cu c ∧ ex c = K) (ne : P ≠ []) (o : IsUnlinkedSegmentList l) (h' : ∀ p ∈ l, ex p.1 < K)
    (z : P.length + sz l ≤ N + 1) (e : ClassEmbedsInProduct φ (P ++ l.map (Q ψ))) : IsGenericClass ψ φ := by
  by_cases z' : l = []
  · exact genericProduct_pts H (fun a k => (h a k).1) (fun a k => (h a k).2) (by simpa [z'] using e)
  obtain ⟨a, b, s1, s2, s3⟩ := embedsInProduct_append_group e ne (by simpa using z')
  have := List.length_pos_iff.2 z'; have := List.length_pos_iff.2 ne
  have ea := sup_eq s1 fun a k => (h a k).1
  refine top H s3 (generic_of_subquotient_unlinked H hN (l := P.map (·, 0)) ⟨List.forall_mem_map.2 fun a k => (h a k).1, List.pairwise_map.2
    (List.pairwise_of_forall_mem_list fun a k b k' => unlinked_of_exponent_eq (h a k).1 (h b k').1 ((h a k).2.trans (h b k').2.symm))⟩
    (by simp [sz, Function.comp_def] at z ⊢; omega) (by
      rwa [List.map_map, List.map_congr_left (f := Q ψ ∘ fun c => (c, 0)) (g := id) fun a k => Q_zero H (h a k).1, List.map_id])) (generic_of_subquotient_unlinked H hN o (by omega) s2)
    (fun u k => (h u (by simpa [ea] using k)).2) fun u k => ?_
  rw [SubquotientOfProduct.supp s2, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe] at k
  obtain ⟨p, hp, k⟩ := (Multiset.mem_bind (s := (l : Multiset (Sg x))) (f := sup ∘ Q ψ)).1 k
  have cp := o.1 p hp
  rw [Function.comp, Q_sup H cp] at k
  obtain ⟨i, -, rfl⟩ := mem_dsc_iff.1 k
  have := h' p hp
  rw [ex_tw cp]; linarith [i.cast_nonneg (α := ℝ)]
end LocalHarmonicAnalysis.ClassTwistDual
end
end
