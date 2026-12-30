import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DeepPrimeRoots.Basic
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension.BorelFiltration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YDeep2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

open ArtinAllFields.Gal.Count

variable {z : Point (Y n b S)} {v : F.Prime}

theorem pt_tri (hv : Wild v) {g : F.G} (hg : g ∈ Dec v) : (z.pt.loc v g).y ∈ tri n z.k (ArtinAllFields.Gal.up v) :=
  z.isPt.tri v hv g hg

theorem δ_mul (hv : Wild v) (g g' : Dec v) (i : Fin (n + 1)) :
    z.pt.δ v i ↑(g * g') = z.pt.δ v i ↑g * z.pt.δ v i ↑g' := by
  have e : (z.pt.loc v ↑(g * g')).y = triangularAlgebraMul z.pt.t (z.pt.loc v ↑g).y (z.pt.loc v ↑g').y := by
    rw [Subgroup.coe_mul, pt_loc_y, loc_mul, groupMul_y_eq_algebraMul, map_orderMul, ← pt_t, ← pt_loc_y, ← pt_loc_y]
  simp only [GPt.δ]
  rw [e, triangularAlgebraMul_eq_mul_of_triangular _ (pt_tri hv g.2) (pt_tri hv g'.2), mul_diag (pt_tri hv g.2) (pt_tri hv g'.2)]

theorem δ_one (i : Fin (n + 1)) : z.pt.δ v i ↑(1 : Dec v) = 1 := by
  simp [GPt.δ, pt_loc_y, loc_one]

theorem δ_inv (hv : Wild v) (g : Dec v) (i : Fin (n + 1)) : z.pt.δ v i ↑g⁻¹ * z.pt.δ v i ↑g = 1 := by
  rw [← δ_mul hv, inv_mul_cancel, δ_one]

theorem δ_ne_zero (hv : Wild v) (g : Dec v) (i : Fin (n + 1)) : z.pt.δ v i ↑g ≠ 0 :=
  right_ne_zero_of_mul_eq_one (δ_inv hv g i)

theorem δ_cont (i : Fin (n + 1)) : IsCont (Y n b S) fun g : Dec v => z.pt.δ v i ↑g := by
  simp only [GPt.δ, pt_loc_y, Matrix.map_apply]
  exact ((cont_loc v i i).algebraMap z.k).comp continuous_subtype_val

theorem p_mem_jac : (p : Y n b S) ∈ nonunits (Y n b S) := (isLocPt_universalPoint n b S).p_mem

theorem add_eq_zero (hp : (p : Y n b S) ∈ z.ker) (B : LocBasis v) (c : Dec v → z.k) (ha : ∀ g g', c (g * g') = c g + c g')
    (hc : IsCont (Y n b S) c) (ht : ∀ g : Dec v, ↑g ∈ Tors v → c g = 0) (h0 : ∀ i, c (B.g i) = 0) : c = 0 := by
  obtain ⟨N, hN, hm, hn⟩ := hc
  have key (m : ℕ) (g : Dec v) : c g ∈ Ring.jacobson (Y n b S) ^ m • N := by
    let M : Submodule (Y n b S) z.k := Ring.jacobson (Y n b S) ^ m • N
    let f : Dec v →* Multiplicative (z.k ⧸ M) :=
      MonoidHom.mk' (fun g => Multiplicative.ofAdd (Submodule.Quotient.mk (c g))) fun g g' => by
        rw [ha, Submodule.Quotient.mk_add, ofAdd_add]
    have hl : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
      (hn m g).mono fun g' hg' => congrArg Multiplicative.ofAdd ((Submodule.Quotient.eq M).2 hg')
    have hP : IsPGroup p f.range := by
      rintro ⟨a, g', rfl⟩
      refine ⟨1, Subtype.ext ?_⟩
      show f g' ^ p ^ 1 = 1
      rw [pow_one]
      show Multiplicative.ofAdd (p • (Submodule.Quotient.mk (c g') : z.k ⧸ M)) = 1
      rw [← Submodule.Quotient.mk_smul, nsmul_eq_mul, p_eq_zero hp, zero_mul]
      rfl
    have e := B.gen _ f hl hP
    have le : Subgroup.closure (insert (f B.s) (Set.range (f ∘ B.g))) ≤ ⊥ := by
      rw [Subgroup.closure_le]
      rintro a (rfl | ⟨i, rfl⟩)
      · simp [f, ht _ B.s_mem]
      · simp [f, h0 i]
    have hg : f g = 1 := by simpa [← e] using le (e ▸ (⟨g, rfl⟩ : f g ∈ f.range))
    exact (Submodule.Quotient.mk_eq_zero M).1 hg
  funext g
  have : Module.Finite (Y n b S) N := Module.Finite.iff_fg.2 hN
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := N) (maximalIdeal (Y n b S)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have : (⟨c g, hm g⟩ : N) ∈ (⊥ : Submodule (Y n b S) N) := by
    rw [← hb, Submodule.mem_iInf]
    intro m
    have h1 := key m g
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at h1
    rw [Submodule.mem_smul_top_iff]
    exact h1
  simpa using this

variable (v) in
def toDec : Tate.Loc (F.G) v.place →* Dec v where
  toFun g := ⟨⟨g.1, g.2.2⟩, Subgroup.mem_subgroupOf.2 g.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem toDec_continuous : Continuous (toDec (F := F) v) :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem toDec_surjective : Function.Surjective (toDec (F := F) v) :=
  fun g => ⟨⟨g.1.1, Subgroup.mem_subgroupOf.1 g.2, g.1.2⟩, rfl⟩

theorem cut_twisted (hp : (p : Y n b S) ∈ z.ker) (hv : Wild v) {ρ : Dec v → z.k} (hρ : ∀ g g', ρ (g * g') = ρ g * ρ g')
    (h1 : ρ 1 = 1) (hρc : IsCont (Y n b S) ρ) (hne : ∃ g, ρ g ≠ 1) :
    Cut z.k (fun c : Dec v → z.k => IsCont (Y n b S) c ∧ ∀ g g', c (g * g') = c g + ρ g * c g') (fun c => c = 0)
      (v.place.locDeg F.G + 1 : ℕ) := by
  let r : MatRep (Tate.Loc (F.G) v.place) Unit z.k :=
    { toFun := fun g => Matrix.diagonal fun _ => ρ (toDec v g)
      map_one' := by rw [map_one, h1]; exact Matrix.diagonal_one
      map_mul' := fun g g' => by rw [map_mul, hρ, Matrix.diagonal_mul_diagonal] }
  have hr (g) (i j : Unit) : r g i j = ρ (toDec v g) := by simp [r]
  have ht : Tate.IsTate (Y n b S) r (MatRep.tate (Y n b S) r) :=
    ⟨p_mem_jac, fun i j => by simpa only [hr] using hρc.comp toDec_continuous, rfl⟩
  obtain ⟨hfin, hrk⟩ := ht.finrank_contCocycles (K := F.K) (w := v.place)
  have hinv : (MatRep.tate (Y n b S) r).lin.invariants = ⊥ := by
    obtain ⟨g₀, hg₀⟩ := hne
    obtain ⟨g₁, hg₁⟩ := toDec_surjective (F := F) g₀⁻¹
    have he (g) : (↑(epsChar (v.place.D ⊓ F.G) (Y n b S) z.k g) : z.k) = 1 := by
      unfold epsChar
      split_ifs with h
      · obtain ⟨w, hw⟩ := F.mu g.1 g.2.2
        simp only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe, RingHom.comp_apply]
        have e : (↑(eps p g.1) : ℤ_[p]) = 1 + p * w := by rw [← hw]; ring
        simp [e, p_eq_zero hp]
      · simp
    refine (Submodule.eq_bot_iff _).2 fun u hu => funext fun a => ?_
    have e := congrFun (hu g₁) a
    simp [MatRep.lin, MatRep.tensor, MatRep.tate, MatRep.twist, MatRep.dual, he, matVecLin, Matrix.mulVec, dotProduct, hr, hg₁] at e
    have e' : (ρ g₀ - 1) * u () = 0 := by rw [sub_mul, one_mul, e, sub_self]
    exact (mul_eq_zero.1 e').resolve_left (sub_ne_zero.2 hg₀)
  let L : (Dec v → z.k) →ₗ[z.k] (Tate.Loc (F.G) v.place → Unit → z.k) :=
    { toFun := fun c g _ => c (toDec v g), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ((cut_sub (contCocycles (Y n b S) r.lin ∅)).comap L).imp ?_ fun c i hc => ?_
  · rw [hrk, hinv, finrank_bot]
    simp [Dual.pDeg, show v.place ∈ pPlaces p from hv]
    change 1 + (v.place.locDeg F.G : ℤ) ≤ v.place.locDeg F.G + 1
    omega
  · have := i ⟨fun g g' => funext fun a => ?_, (hc.1.comp toDec_continuous).map (LinearMap.pi fun _ => LinearMap.id), by simp⟩
    · funext g
      obtain ⟨g', rfl⟩ := toDec_surjective (F := F) g
      exact congrFun (congrFun this g') ()
    · show c (toDec v (g * g')) = c (toDec v g) + _
      rw [map_mul, hc.2]
      simp [MatRep.lin, MatRep.tensor, matVecLin, Matrix.mulVec, dotProduct, hr, L]

variable {u : Bool}

theorem mul_lead {x y h h' : Mat n z.k} {i l : Fin (n + 1)} (hx : x ∈ tri n z.k u) (hy : y ∈ tri n z.k u) {a : ℕ}
    (hh : Count.Fil u a h) (hh' : Count.Fil u a h') (e : pos u l = pos u i + a) :
    (h * y + x * h') i l = h i l * y l l + x i i * h' i l := by
  rw [Matrix.add_apply, hh.mul_apply (fil_zero.2 hy) l e rfl, (fil_zero.2 hx).mul_apply hh' i rfl e]

variable (z) in
def Low (v : F.Prime) (i k : Fin (n + 1)) (a : Fin (n + 1) × Fin (n + 1)) (h : Dec v → Mat n z.k) : Prop :=
  (IsLocTan z v h ∧ (∀ g : Dec v, ↑g ∈ Tors v → h g i k = 0) ∧ ∀ g, h g i i = h g k k) ∧
    ∀ g, Count.Fil (ArtinAllFields.Gal.up v) (pos (ArtinAllFields.Gal.up v) a.2 - pos (ArtinAllFields.Gal.up v) a.1) (h g)

theorem cut_entry (hp : (p : Y n b S) ∈ z.ker) (hv : Wild v) (B : LocBasis v) {i k : Fin (n + 1)}
    (honly : ∀ a c, pos (ArtinAllFields.Gal.up v) a < pos (ArtinAllFields.Gal.up v) c → (∀ g : Dec v, z.pt.δ v a ↑g = z.pt.δ v c ↑g) → a = i ∧ c = k)
    (a : Fin (n + 1) × Fin (n + 1)) (ha : pos (ArtinAllFields.Gal.up v) a.1 ≤ pos (ArtinAllFields.Gal.up v) a.2) :
    Cut z.k (Low z v i k a) (fun h => ∀ g, h g a.1 a.2 = 0) (v.place.locDeg F.G + 1 : ℕ) := by
  obtain ⟨a₁, a₂⟩ := a
  simp only at ha ⊢
  let c : (Dec v → Mat n z.k) →ₗ[z.k] (Dec v → z.k) :=
    { toFun := fun h g => h g a₁ a₂ * z.pt.δ v a₂ ↑g⁻¹
      map_add' := fun h h' => funext fun g => by simp [add_mul]
      map_smul' := fun r h => funext fun g => by simp [mul_assoc] }
  have tw (h) (hh : Low z v i k (a₁, a₂) h) (g g' : Dec v) :
      c h (g * g') = c h g + (z.pt.δ v a₁ ↑g * z.pt.δ v a₂ ↑g⁻¹) * c h g' := by
    show h (g * g') a₁ a₂ * z.pt.δ v a₂ ↑(g * g')⁻¹ = _
    rw [hh.1.1.mul, mul_lead (pt_tri hv g.2) (pt_tri hv g'.2) (hh.2 g) (hh.2 g') (by dsimp only; omega), mul_inv_rev, δ_mul hv]
    show (h g a₁ a₂ * z.pt.δ v a₂ ↑g' + z.pt.δ v a₁ ↑g * h g' a₁ a₂) * (z.pt.δ v a₂ ↑g'⁻¹ * z.pt.δ v a₂ ↑g⁻¹)
      = h g a₁ a₂ * z.pt.δ v a₂ ↑g⁻¹ + z.pt.δ v a₁ ↑g * z.pt.δ v a₂ ↑g⁻¹ * (h g' a₁ a₂ * z.pt.δ v a₂ ↑g'⁻¹)
    linear_combination h g a₁ a₂ * z.pt.δ v a₂ ↑g⁻¹ * δ_inv (z := z) hv g' a₂
  have cc (h) (hh : Low z v i k (a₁, a₂) h) : IsCont (Y n b S) (c h) :=
    (hh.1.1.cont a₁ a₂).mul ((δ_cont a₂).comp continuous_inv)
  have back (h) (e : c h = 0) (g) : h g a₁ a₂ = 0 := by
    have e1 : h g a₁ a₂ * z.pt.δ v a₂ ↑g⁻¹ = 0 := congrFun e g
    exact (mul_eq_zero.1 e1).resolve_right (δ_ne_zero hv _ _)
  by_cases heq : ∀ g : Dec v, z.pt.δ v a₁ ↑g = z.pt.δ v a₂ ↑g
  · classical
    refine cut_of Finset.univ (fun j => (LinearMap.proj (B.g j)).comp c) (by simp) fun h hh h0 => back h ?_
    refine add_eq_zero hp B (c h) (fun g g' => ?_) (cc h hh) (fun g hg => ?_) fun j => h0 j (Finset.mem_univ _)
    · rw [tw h hh, heq, mul_comm (z.pt.δ v a₂ ↑g), δ_inv hv, one_mul]
    · show h g a₁ a₂ * _ = 0
      rcases ha.lt_or_eq with hlt | heq'
      · obtain ⟨rfl, rfl⟩ := honly a₁ a₂ hlt heq
        rw [hh.1.2.1 g hg, zero_mul]
      · obtain rfl := (pos_inj _).1 heq'
        rw [hh.1.1.tors g hg, zero_mul]
  · push Not at heq
    obtain ⟨g₀, hg₀⟩ := heq
    refine ((cut_twisted hp hv (ρ := fun g => z.pt.δ v a₁ ↑g * z.pt.δ v a₂ ↑g⁻¹) (fun g g' => ?_) ?_
      ((δ_cont a₁).mul ((δ_cont a₂).comp continuous_inv)) ⟨g₀, fun e => hg₀ ?_⟩).comap c).imp le_rfl
      fun h hi hh => back h (hi ⟨cc h hh, tw h hh⟩)
    · rw [mul_inv_rev, δ_mul hv, δ_mul hv]; ring
    · rw [_root_.inv_one, δ_one, δ_one, one_mul]
    · linear_combination z.pt.δ v a₂ ↑g₀ * e - z.pt.δ v a₁ ↑g₀ * δ_inv (z := z) hv g₀ a₂

theorem cut_root (hp : (p : Y n b S) ∈ z.ker) (hv : Wild v) (B : LocBasis v) {i k : Fin (n + 1)} (hik : i ≠ k)
    (honly : ∀ a c, pos (ArtinAllFields.Gal.up v) a < pos (ArtinAllFields.Gal.up v) c → (∀ g : Dec v, z.pt.δ v a ↑g = z.pt.δ v c ↑g) → a = i ∧ c = k) :
    Cut z.k (fun h : Dec v → Mat n z.k => IsLocTan z v h ∧ (∀ g : Dec v, ↑g ∈ Tors v → h g i k = 0) ∧ ∀ g, h g i i = h g k k)
      (fun h => h = 0) ((v.place.locDeg F.G + 1 : ℕ) * ((β n : ℤ) - 1)) := by
  classical
  let I := roots n (ArtinAllFields.Gal.up v) ∪ ((Finset.univ.erase k).image fun a => (a, a))
  have hd : Disjoint (roots n (ArtinAllFields.Gal.up v)) ((Finset.univ.erase k).image fun a => (a, a)) :=
    Finset.disjoint_left.2 fun a h h' => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h'
      simp at h
  have hI : (I.card : ℤ) = (β n : ℤ) - 1 := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ fun a c e => (Prod.ext_iff.1 e).1,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have := card_roots n (ArtinAllFields.Gal.up v)
    omega
  have hle : ∀ a ∈ I, pos (ArtinAllFields.Gal.up v) a.1 ≤ pos (ArtinAllFields.Gal.up v) a.2 := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h
    · exact (mem_roots.1 h).le
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h; exact le_rfl
  obtain ⟨s, hs, H⟩ := Cut.all I fun a ha => cut_entry hp hv B honly a (hle a ha)
  refine ⟨s, hs.trans ?_, fun h hh h0 => ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, hI, mul_comm]
  have fil (m : ℕ) : ∀ g, Count.Fil (ArtinAllFields.Gal.up v) m (h g) := by
    induction m with
    | zero => exact fun g => fil_zero.2 (hh.1.tri g)
    | succ m ih =>
      have mem (a c) (e : pos (ArtinAllFields.Gal.up v) c = pos (ArtinAllFields.Gal.up v) a + m) (ha : (a, c) ∈ I) (g) : h g a c = 0 :=
        H h trivial h0 (a, c) ha ⟨hh, fun g => by
          show Count.Fil _ (pos _ c - pos _ a) _
          rw [e, Nat.add_sub_cancel_left]; exact ih g⟩ g
      intro g a c hlt
      rcases Nat.lt_or_ge (pos (ArtinAllFields.Gal.up v) c) (pos (ArtinAllFields.Gal.up v) a + m) with h' | h'
      · exact ih g a c h'
      have e : pos (ArtinAllFields.Gal.up v) c = pos (ArtinAllFields.Gal.up v) a + m := by omega
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain rfl := (pos_inj _).1 (by simpa using e)
        by_cases hk : c = k
        · subst hk
          rw [← hh.2.2 g]
          exact mem i i rfl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, by simp [hik], rfl⟩)) g
        · exact mem c c rfl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨c, by simp [hk], rfl⟩)) g
      · exact mem a c e (Finset.mem_union_left _ (mem_roots.2 (by simp only; omega))) g
  funext g; ext a c
  exact fil (n + 1) g a c (by have := pos_le (ArtinAllFields.Gal.up v) c; omega)

end ArtinAllFieldsProofs.YDeep2
