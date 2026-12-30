import Gln.ArtinConjecture.AllFields.Complexes.Boundary.ParabolicPushforward
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaCorrespondence
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
noncomputable section
open scoped Classical
namespace ArtinAllFields.Bd
open Matrix Module Ch ArtinAllFields.Cx Lc Md Topology
open Kron (IsTest IsDist)
open Zeta (lat inc Hyp)
variable {p n g : ℕ} [Fact p.Prime] [NeZero n] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {Ψ : ParabolicCoefficientSystem n K R b W} {c c' : Ker (n + 1) (n + 1) K R} {la : (Af K)ˣ → R}
  {s : List (SubspaceFlagVertex K (n + 1))} {r t : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K (n + 1))}
  {f : GA K (n + 1) → W} {y : Mat K (n + 1) (n + 1)} {a x : GA K (n + 1)}

namespace Md

variable (X b n) in
theorem isFund_par : (parFib n K b).IsFund (dimX K (n + 1)) (X.latAct.comp (par (endSub n K b)).subtype) X.good (parFund n X b) :=
  have := X.totallyComplex
  have := NeZero.pos n
  (X.isFund (n + 1) (n + 1)).cut _ (by split_ifs <;> omega) (by split_ifs <;> omega)

variable (X b) in
theorem par_classes {U : Subgroup (GA K (n + 1))} (o : IsOpen (U : Set (GA K (n + 1)))) :
    ∃ T : Finset (GA K (n + 1)), ∀ a ∈ adelicParabolic₂ n X b, ∃ γ : par (endSub n K b), ∃ u ∈ U, X.emb γ.1 * a * u ∈ T := by
  have o' := o.preimage continuous_levi
  obtain ⟨T₁, h₁⟩ := X.finite_classes (U := (U.comap levi).comap (MonoidHom.inl (GA K n) (GA K 1))) (o'.preimage (.prodMk_left 1))
  obtain ⟨T₂, h₂⟩ := X.finite_classes (U := (U.comap levi).comap (MonoidHom.inr (GA K n) (GA K 1))) (o'.preimage (.prodMk_right 1))
  refine ⟨(T₁ ×ˢ T₂).image levi, ?_⟩
  rintro _ ⟨w, m, rfl⟩
  obtain ⟨γ₁, u₁, m₁ : levi (u₁, 1) ∈ U, e₁⟩ := h₁ m.1
  obtain ⟨γ₂, u₂, m₂ : levi (1, u₂) ∈ U, e₂⟩ := h₂ m.2
  obtain ⟨z, hz : (X.cell b w m)⁻¹ * X.cell b (algebraMap K (Af K) ∘ z) m ∈ U⟩ := ArtinSoluble.Z.K.Ad.dense_diag.exists_mem_open
    (o.preimage (f := fun z => (X.cell b w m)⁻¹ * X.cell b z m) ((((continuous_nat X).comp (continuous_rad b)).mul_const (levi m)).const_mul _)) ⟨w, by simp⟩
  refine ⟨⟨_, mul_mem (levi_mem_par b (γ₁, γ₂)) (inv_mem (rad_mem_par b z))⟩, _, mul_mem hz (mul_mem m₁ m₂),
    Finset.mem_image.2 ⟨(X.emb γ₁, X.emb γ₂) * m * ((u₁, 1) * (1, u₂)), by simp [e₁, e₂], ?_⟩⟩
  simp only [map_mul, map_inv, emb_levi, emb_rad, Side.cell]; group

theorem finrank_end : finrank K (endSub n K b) = if b then n else 1 := by rw [EndAndLeviPositions.finrank_end]; cases b <;> simp [endType]

theorem shares_pair {F G : CoordSubspace K (n + 1)} (sh : Shares (r.map Prod.fst) (F, finrank K G)) (le : r.map Prod.snd ⊆ s) (h : G = ⊥ ∨ G = ⊤ ∨ Shares s G) :
    Shares (r.map pairUp) (F, G) :=
  List.forall_mem_map.2 fun _ m => ⟨sh _ (List.mem_map_of_mem m), h.imp_right (.imp_right fun k => k _ (le (List.mem_map_of_mem m)))⟩

theorem shares_pairUp_of_subset (ok : (parFib n K b).ok (r.map Prod.fst)) (le : r.map Prod.snd ⊆ s) (sh : Shares s (endSub n K b)) :
    Shares (r.map pairUp) (endSub n K b, endSub n K b) := shares_pair (by rw [finrank_end]; exact ok.2) le (.inr (.inr sh))

variable (b) in
def Fits (t : List (FibreVertex₂ K (n + 1))) : Prop := ∀ (F : CoordSubspace K (n + 1)) i, Shares t (F, i) → i = 0 ∨ i = (if b then n else 1) ∨ i = n + 1 → finrank K F = i

theorem fits (lev : IsLev p S') (rel : Tr.Rel S' y x) (hy : y ∈ (X.site _ _ R).supp (r.map pairUp)) (le : r.map Prod.snd ⊆ s) (sh : Shares s (endSub n K b)) :
    Fits b (r.map Prod.fst) := fun F i k e => by
  obtain ⟨G, hG, rfl⟩ : ∃ G : CoordSubspace K (n + 1), (G = ⊥ ∨ G = ⊤ ∨ Shares s G) ∧ finrank K G = i := by
    rcases e with rfl | rfl | rfl
    exacts [⟨⊥, by simp⟩, ⟨_, .inr (.inr sh), finrank_end⟩, ⟨⊤, by simp⟩]
  exact rel.finrank_eq X lev (F := (F, G)) fun v _ => hy _ (shares_pair k le hG) v trivial

theorem Fits.not_bd {t : List (FibreVertex₂ K (n + 1))} (h : Fits b t) (ne : t ≠ []) (ok : (parFib n K b).ok t) : ¬ (parFib n K b).bd t := by
  rintro ⟨⟨F, i⟩, sh, e, h0, h1, h2⟩
  have k := h F i sh e
  obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil t ne
  dsimp only at e
  rcases e with rfl | rfl | rfl
  · exact h0 (Prod.ext (Submodule.finrank_eq_zero.1 k) rfl)
  · have k := k.trans (finrank_end (K := K)).symm
    exact h1 (Prod.ext ((v.chain.total (sh v m) (ok.2 v m)).elim (fun l => Submodule.eq_of_le_of_finrank_eq l.1 k)
      fun l => (Submodule.eq_of_le_of_finrank_eq l.1 k.symm).symm) rfl)
  · exact h2 (Prod.ext (Submodule.eq_top_of_finrank_eq (by simpa using k)) rfl)

theorem rel_tri (rel : Tr.Rel S' y x) (hy : y ∈ tri n X b) : part S' x ∈ adelicParabolic₂ n X b := val_mem_tri.1 fun v t z m => by
  rw [map_part]
  split_ifs with k
  · exact rel.map k ▸ hy v t z m
  · rwa [one_mulVec]

theorem zetaKernel_congr₂ {U} {Φ : _ → R} {f'} (e : ∀ x, Tr.Rel S' (y * a.val) x → f x = f' x) : X.zetaKernel S' U Φ la f (a, y) = X.zetaKernel S' U Φ la f' (a, y) :=
  finsum_congr fun _ => if_ctx_congr .rfl (fun k => by rw [e _ k.symm]) fun _ => rfl

theorem zetaKernel_eq_zero₃ {U} {Φ : _ → R} (e : ∀ x, Tr.Rel S' (y * a.val) x → f x = 0) : X.zetaKernel S' U Φ la f (a, y) = 0 :=
  (zetaKernel_congr₂ (f' := 0) e).trans (by simp [Side.zetaKernel])

theorem parKer_ite {D} (le : adelicParabolic₂ n X b ≤ D) :
    (parKer X b S' la fun a => if part S' a ∈ D then f a else 0) = fun z => if part S' z.1 ∈ D then parKer X b S' la f z else 0 := by
  ext ⟨a, y⟩
  by_cases hy : y ∈ tri n X b <;> simp only [parKer, onTri_apply, hy, if_true, if_false, ite_self]
  have key (x) (rel : Tr.Rel S' (y * a.val) x) : part S' x ∈ D ↔ part S' a ∈ D := by
    have := rel.mul a⁻¹
    rw [Units.mul_inv_cancel_right] at this
    simpa using mul_mem_cancel_left (y := part S' a) (le (rel_tri this hy))
  split_ifs with k
  exacts [zetaKernel_congr₂ fun x rel => if_pos ((key x rel).2 k), zetaKernel_eq_zero₃ fun x rel => if_neg (mt (key x rel).1 k)]

theorem parKer_zero : parKer X b S' la (0 : GA K (n + 1) → W) = 0 := by ext; simp [parKer, onTri_apply, Side.zetaKernel]

theorem parKer_ne {z} (ne : parKer X b S' la f z ≠ 0) : z.2 ∈ tri n X b ∧ ∃ g, Tr.Rel S' z.2 g := (ite_ne_right_iff.1 ne).imp_right (Tr.rel_of_ne X)

end Md

namespace IsPar
variable (h : IsPar X S' A Ψ)
include h

theorem right (m : f ∈ Ψ.sub []) : ∀ u ∈ cong p K _, ∀ a, f (a * part S'ᶜ u) = f a := fun u hu a => by
  obtain ⟨D, -, ex⟩ := h.exists_ext
  obtain ⟨f, hf, rfl⟩ := ex f m
  simp [part_part, hf.2.1 u hu]

theorem lattices (m : f ∈ Ψ.sub []) : ∃ T : Finset (GA K (n + 1) ⧸ lat p _ S'), ∀ a : GA K (n + 1), ↑a ∉ T → f a = 0 := by
  obtain ⟨D, -, ex⟩ := h.exists_ext
  obtain ⟨f, hf, rfl⟩ := ex f m
  exact (coef_lattices subset_rfl hf).imp fun T e a k => by simp [e a k]

variable (hl : IsClassFn S' la)
include hl

theorem isStdZ : X.IsStdZ S' (0 : Ker (n + 1) (n + 1) K R) la :=
  Side.isStdZ h.lev h.nil ⟨⟨rfl, fun _ _ => .zero, by simp, by simp⟩, by simp, by simp [ArtinSoluble.Z.K.cob_zero]⟩ hl

theorem onLat_parKer (m : f ∈ Ψ.sub []) (x y) : (onLat p S' x fun a => parKer X b S' la f (a, y)) ∈ Ψ.sub [] := by
  by_cases! z : ∀ a, parKer X b S' la f (a, y) = 0
  · simp only [z]; exact h.cut 0 (zero_mem _) x
  obtain ⟨hy : y ∈ _, g, rel : Tr.Rel S' y g⟩ := parKer_ne z.choose_spec
  obtain ⟨ι, _, o, reps⟩ : ∃ (ι : Type) (_ : Fintype ι) (o : ι → GA K _), Tr.Reps S' (cong p K _) o f := by
    obtain ⟨D, -, ex⟩ := h.exists_ext
    obtain ⟨f, hf, rfl⟩ := ex f m
    obtain ⟨ι, _, o, reps⟩ := Tr.exists_reps isLv_congruence_group hf
    exact ⟨ι, ‹_›, o, reps.mono (by simp +contextual)⟩
  have (x : GA K (n + 1)) : ∃ t ∈ adelicParabolic₂ n X b, t⁻¹ * x ∈ lat p _ S' := let ⟨_, _, e⟩ := exists_lat X b h.lev x; ⟨_, cell_mem, e⟩
  choose t ht e using this
  rw [← onLat_congr (e x)]
  convert h.cut _ (Submodule.sum_mem (t := .univ) _ fun i _ => Submodule.smul_mem _ (Tr.wt X S' stdTest la (t x) y (mix S' (g * t x, o i)))
    (h.left f m _ (mul_mem (rel_tri rel hy) (part_mem_adelicParabolic₂ S'ᶜ (mul_mem (ht (o i)) (inv_mem (ht x))))))) (t x) using 1
  refine Set.indicator_congr fun a k => ?_
  obtain ⟨u, rfl⟩ := mul_left_surjective (t x) a
  rw [Set.mem_setOf, inv_mul_cancel_left] at k
  rw [parKer, onTri_apply, if_pos hy, Tr.zker_mul_eq_sum_over_lattice X (h.isStdZ hl).toZ'.1 (h.right m) reps rel k, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (.trans (congrArg f ?_) (h.right m _ (mem_lat.1 (mul_mem (inv_mem k) (e (o i)))) _))
  apply eq_of_parts S' <;> simp [part_part, mix_eq, mul_assoc]

theorem slice_mem (m : f ∈ Ψ.sub []) (ne : s ≠ []) (l y) :
    (fun a => {z | s.map (X.zetaLattice S' (cong p K _) · z) = l}.indicator (parKer X b S' la f) (a, y)) ∈ Ψ.sub [] := by
  by_contra k
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (ne_of_mem_of_not_mem (Ψ.sub []).zero_mem k).symm
  obtain ⟨rfl, nz⟩ := Set.indicator_apply_ne_zero.1 hx
  obtain ⟨-, g, rel⟩ := parKer_ne nz
  refine k (Set.mem_of_eq_of_mem (funext fun a => ?_) (h.onLat_parKer hl m x y))
  rw [onLat_apply, Set.indicator_apply]
  exact if_congr (eq_comm.trans ((rel.map_zetaLattice_eq_iff X rel isLv_congruence_group ne x a).trans (and_iff_right (by simp)))) rfl rfl

theorem isPull : (parFib n K b).IsPull (X.latAct.comp (par (endSub n K b)).subtype) X.good Ψ (parabolicCorrespondence X b Ψ) (fun γ => X.mv (γ.1.1, γ.2.1))
    (parKer X b S' la) (X.zetaLattice S' (cong p K _)) := by
  have T := (h.isStdZ hl).isTransfer (π := (⊤ : Submodule R (_ → W))) subset_rfl h.supp
  obtain ⟨D, hD, ex⟩ := h.exists_ext
  have ne {s} {r : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K (n + 1))} (n : r ≠ []) (le : r.map Prod.snd ⊆ s) : s ≠ [] := by rintro rfl; simp [n] at le
  refine ⟨h.valid, h.parabolicCorrespondence_valid₂, fun _ => by rw [h.act]; rfl, Tr.mv_one X, fun γ δ => Tr.mv_mul X (γ.1.1, γ.2.1) (δ.1.1, δ.2.1), fun γ z => ?_,
    fun s ne => ⟨fun f m f' m' => ?_, fun r f m => ?_⟩, fun γ j f m => ?_, fun j f _ z nz => ?_, fun s ne f _ => ?_, fun s f M l r n ok le => ?_,
    fun s f M l r n ok le o => ?_⟩
  · exact ⟨.smulOfUnit (eps p X.P R (X.cls (X.emb γ.2.1) ^ (n + 1) / X.cls (X.emb γ.1.1) ^ (n + 1))), fun x => by
      simp only [parabolicCorrespondence, ← Tr.mv_mul, inv_mul_cancel, Tr.mv_one]; rfl⟩
  · obtain ⟨f, k, rfl⟩ := ex f (h.mem_nil m)
    obtain ⟨f', k', rfl⟩ := ex f' (h.mem_nil m')
    simp only [Pi.add_def, ← ite_add_zero, parKer_ite hD]
    rw [parKer, ← Pi.add_def, (T.lin s ne).add f k f' k', map_add]; rfl
  · obtain ⟨f, k, rfl⟩ := ex f (h.mem_nil m)
    simp only [Pi.smul_def, smul_ite_zero, parKer_ite hD]
    rw [parKer, ← Pi.smul_def, (T.lin s ne).smul r f k, map_smul]; rfl
  · obtain ⟨f, k, rfl⟩ := ex f (h.mem_nil m)
    have e (a : GA K (n + 1)) : part S' ((X.emb γ.2.1)⁻¹ * a) ∈ D ↔ part S' a ∈ D := by
      rw [map_mul, mul_mem_cancel_left (hD (part_mem_adelicParabolic₂ S' (inv_mem (emb_mem γ.2))))]
    simp only [h.ρ, e, parKer_ite hD]
    refine funext fun z => (smul_ite_zero ..).trans (if_congr ?_
      (congrFun ((ρ_onTri (Ψ := Ψ) γ).trans (congrArg (onTri R X b) (T.eqv γ.1.1 γ.2.1 j f k))) z) rfl)
    rw [Side.mv, map_mul]; exact mul_mem_cancel_left (hD (part_mem_adelicParabolic₂ S' (emb_mem γ.1⁻¹)))
  · obtain ⟨-, g, rel⟩ := parKer_ne nz
    exact ⟨Set.mem_of_eq_of_mem (rel.zetaLattice_eq_smul X j z.1) (X.coset_good isOpen_cong le_rfl _), fun γ => by rw [h.act]; exact rel.zlat_mv_eq_latAct X (γ.1.1, γ.2.1) j z.1⟩
  · obtain ⟨T, hT⟩ := par_classes X b (n := n) (U := Tr.fix X S' (cong p K _) s ⊓ lat p _ S') ((Tr.isOpen_fix X isLv_congruence_group s).inter (Tr.isOpen_off isLv_congruence_group))
    refine ⟨T.image fun t => s.map (X.zetaLattice S' (cong p K _) · (t, t⁻¹.val)), fun ⟨a, y⟩ nz => ?_⟩
    obtain ⟨hy, g, rel : Tr.Rel S' y g⟩ := parKer_ne nz
    obtain ⟨w, m, e⟩ := exists_lat X b h.lev a
    obtain ⟨γ, u, hu, k⟩ := hT _ (mul_mem (inv_mem (rel_tri rel hy)) (part_mem_adelicParabolic₂ S'ᶜ (cell_mem (w := w) (m := m))))
    refine ⟨γ, Finset.mem_image.2 ⟨_, k, .trans ?_ (List.map_congr_left fun j _ => rel.zlat_mv_eq_latAct X (γ.1, 1) j a)⟩⟩
    simp only [one_smul]
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 (inv_mem hu)
    refine (Tr.Rel.map_zetaLattice_eq_iff X rfl (rel.mv X (γ.1, 1)) isLv_congruence_group ne _ _).2 ⟨?_, ?_⟩
    · rw [Tr.mem_fix] at h1 ⊢
      simpa [part_part, mul_assoc] using h1
    · simpa [Tr.mem_off, mem_lat, part_part, mul_assoc] using mul_mem h2 e
  · obtain rfl | ⟨sh, m⟩ := h.mem_sub.1 M
    · simp [parKer_zero]
    have sl := h.slice_mem hl m (ne n le) l
    obtain ⟨f, k, rfl⟩ := ex f m
    convert onTri_mem (X := X) (shares_pairUp_of_subset ok le sh) ((mem_schwartzTensor.1 (T.sub s (ne n le) f k l)).1.comp
      (fun f a => if part S' a ∈ D then f a else 0) (by ext; simp)) (fun y hy => ?_) fun y _ => sl y using 1
    · ext z
      by_cases hz : z.2 ∈ tri _ X b <;> simp [parKer, onTri_apply, hz]
    · ext a
      rw [parKer_ite hD]
      by_cases ha : part S' a ∈ D <;> simp [parKer, onTri_apply, hy, ha, Set.indicator_apply]
  obtain rfl | ⟨sh, m⟩ := h.mem_sub.1 M
  · simp [parKer_zero]
  refine fun y hy => (h.null _ (by simpa) (shares_forget (shares_pairUp_of_subset ok le sh)) _ (h.slice_mem hl m (ne n le) l y)).2
    fun a ha => Set.indicator_apply_eq_zero.2 fun _ => by_contra fun nz => ?_
  obtain ⟨tr, g, rel⟩ := parKer_ne nz
  have z := (h.null s (ne n le) sh f m).1 (o.resolve_left ((fits h.lev rel hy le sh).not_bd (by simpa) ok))
  refine nz ((if_pos tr).trans (zetaKernel_eq_zero₃ fun x k => z x (k.alive X subset_rfl h.supp fun G sh => ?_)))
  obtain ⟨F, al, st⟩ := Tr.partner (σ := X.shape _ _ R) (π := id) (y := y) ha (by rwa [Tr.supp, Prod.map_id, List.map_id]) ok.1 le G sh (Tr.isShape X)
  exact ⟨F, al, rel.finrank_eq X h.lev (F := (F, G)) fun v _ => st v trivial, fun v _ => st v trivial⟩

theorem isHom_pull : IsHom (dimX K (n + 1)) (parPull X b S' la Ψ) := (h.isPull hl).isHom (isFund_par n X b).1

theorem isCo {M : Type} [AddCommGroup M] [Module R M] (hc : (parSite n R X b).IsCochain c) {η : _ → _ → M} (hη : Ψ.IsCo η) :
    Ψ.IsCo (parZetaCo X S' b c la η) := (h.isPull hl).isCo_pull (isFund_par n X b).1 ((h.isCap hc).isCo h.parabolicCorrespondence_valid₂ h.valid hη)

theorem eq_comp (hc : (parSite n R X b).IsCochain c) :
    parZeta X S' b c la Ψ = (parabolicCorrespondence X b Ψ).cap Ψ forget (dimX K (n + 1)) (parPush X b c) ∘ₗ parPull X b S' la Ψ :=
  ((h.isPull hl).isCo (isFund_par n X b).1 ((h.isCap hc).isCo h.parabolicCorrespondence_valid₂ h.valid Ψ.isCo_of)).2

theorem desc_eq {M : Type} [AddCommGroup M] [Module R M] (hc : (parSite n R X b).IsCochain c) {η : _ → _ → M} (hη : Ψ.IsCo η) :
    Ψ.desc (parZetaCo X S' b c la η) = Ψ.desc η ∘ₗ parZeta X S' b c la Ψ := by
  have co := (h.isCap (g := dimX K (n + 1)) hc).isCo h.parabolicCorrespondence_valid₂ h.valid hη
  rw [h.eq_comp hl hc, ← LinearMap.comp_assoc]
  exact ((h.isPull hl).isCo (isFund_par n X b).1 co).2.trans (congrArg (· ∘ₗ parPull X b S' la Ψ)
    (Sys.hom_ext fun r _ x m => (co.desc_of m).trans ((h.isCap hc).desc_cap h.parabolicCorrespondence_valid₂ h.valid hη m).symm))

theorem isHom (hc : (parSite n R X b).IsCocycle (dimX K (n + 1)) c) : IsHom 0 (parZeta X S' b c la Ψ) := by
  rw [h.eq_comp hl hc.1]
  have a := h.isHom_pull hl
  have k := (h.isCocycle hc).isHom h.parabolicCorrespondence_valid₂ h.valid
  exact ⟨fun i x m => by simpa using k.deg (a.deg m), fun x => by simp [k.comm, a.comm]⟩

theorem htpy (hc : (parSite n R X b).IsCochain c) (ex : (parSite n R X b).IsExact (c - c')) :
    Htpy R 0 (parZeta X S' b c la Ψ) (parZeta X S' b c' la Ψ) := by
  obtain ⟨k, hk, e⟩ := ex
  obtain ⟨c', nil, e, E⟩ : ∃ c'' : Ker _ _ K R, c'' [] = 0 ∧ (∀ s U, (parSite n R X b).allowed s → IsTest .univ U → c'' s U = c s U - cob (k · U) s) ∧
      parZeta X S' b c' la Ψ = parZeta X S' b c'' la Ψ := by
    refine ⟨fun s => if s = [] then 0 else c' s, if_pos rfl, fun s U al t => ?_, ?_⟩
    · by_cases z : s = []
      · simp [z, hc.nil, cob]
      · simp [z, ← e s U al t]
    · unfold parZeta parZetaCo
      refine congrArg (fun η => Ψ.desc fun s f => (parFib n K b).pull (dimX K (n + 1)) (parFund n X b) (X.zetaLattice S' (cong p K _)) η s (parKer X b S' la f))
        (funext₂ fun r x => ?_)
      obtain z | ⟨-, z⟩ := CapAux.faces (dimX K (n + 1)) r
      · simp only [cup, z, List.map_nil, Sys.of_nil]
      · unfold cup push
        simp only [List.map_eq_nil_iff, List.ne_nil_of_length_eq_add_one z, if_false]
  have al {s t} (a : (parSite n R X b).allowed s) (le : t ⊆ s) : (parSite n R X b).allowed t := fun v m => a v (le m)
  have hc' : (parSite n R X b).IsCochain c' := by
    refine ⟨nil, fun s a => ((hc.dist s a).sub (.cob fun t le => hk.dist t (al a le))).congr fun U => e s U a, fun s U a t d => ?_, fun g m s U a t => ?_⟩
    · rw [e s U a t, hc.supp s U a t d, sub_eq_zero, ← ArtinSoluble.Z.K.cob_zero (s := s)]
      exact ArtinSoluble.Z.K.cob_congr fun u le _ => (hk.supp u U (al a le) t 
        (Set.disjoint_left.2 fun y u hy => Set.disjoint_left.1 d u fun F sh => hy F fun v m => sh v (le m))).symm
    · rw [e s U a t, e, mul_sub, hc.sym g m s U a t, ArtinSoluble.Z.K.cob_map, sub_right_inj]
      · exact (ArtinSoluble.Z.K.map_cob (AddMonoidHom.mulLeft g.2.2) ..).trans (ArtinSoluble.Z.K.cob_congr fun u le _ => hk.sym g m u U (al a le) t)
      all_goals obtain ⟨γ, m, rfl⟩ := m
      exacts [shares_mv ⟨_, m.1⟩ ⟨_, m.2⟩ a, t.image (Tr.mvHomeo X γ) (Set.mapsTo_univ _ _)]
  obtain ⟨H, dg, eq⟩ := h.htpy_push (g := dimX K (n + 1)) hc hc' ⟨k, hk, fun s U a t => by simp [e s U a t]⟩ (by simp [dimX])
  have a := h.isHom_pull hl
  rw [E, h.eq_comp hl hc, h.eq_comp hl hc']
  exact ⟨H ∘ₗ parPull X b S' la Ψ, fun i x m => by simpa [add_assoc] using dg (a.deg m), fun x => by simp [eq, a.comm]⟩

end ArtinAllFields.Bd.IsPar
