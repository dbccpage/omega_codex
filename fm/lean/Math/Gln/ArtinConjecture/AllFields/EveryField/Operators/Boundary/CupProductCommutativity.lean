import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.DistributionFamilies
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.CupProduct
import Gln.ArtinConjecture.AllFields.Chains.CapCommutation
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Function Set
namespace ArtinAllFields.EF.Op.KernelFaceBaseChange
open Ch ArtinAllFields.Cx Lc KernelFaces
open Kron (Site IsTest IsDist)
open ArtinSoluble.Z.K (cob_map cob_congr cob_mul)
variable {V V' X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing A] {O : Set X} {O' : Set Y} {μ : Set X → A} {ν : Set Y → A} {S : Site V X A} {g g' : ℕ}

theorem integ_ring {R : Type} [CommRing R] (φ : A →+* R) (d : IsDist O μ) {f : X → A} (s : IsSch O f) {μ' : Set X → R} (e : ∀ U, IsTest O U → μ' U = φ (μ U)) :
    (integ μ' fun x => φ (f x)) = φ (integ μ f) := (integ_congr (s.comp φ φ.map_zero) fun U t _ => e U t).trans (integ_mapₛₗ d s φ.toSemilinearMap)

theorem smooth_smul {G Z : Type} [Group G] [TopologicalSpace G] [ContinuousInv G] [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
    [TopologicalSpace Z] [CompactSpace Z] {u v : Z → G} (hu : Continuous u) (hv : Continuous v) {U : Set (X × Y)} (c : IsCompact U) (o : IsClopen U) :
    IsLocallyConstant fun z => Prod.map (u z • ·) (v z • ·) ⁻¹' U := by
  have k := o.preimage (f := fun x : Z × X × Y => (u x.1 • x.2.1, v x.1 • x.2.2)) (by fun_prop)
  refine slice_smooth (((isCompact_univ.prod c).image (f := fun x : Z × X × Y => (x.1, (u x.1)⁻¹ • x.2.1, (v x.1)⁻¹ • x.2.2)) (by fun_prop)).of_isClosed_subset k.1 ?_) k
  exact fun x m => ⟨(x.1, _), ⟨trivial, mem_preimage.1 m⟩, by simp⟩

theorem exact_trans {a b c} (h : S.IsExact (a - b)) (k : S.IsExact (b - c)) : S.IsExact (a - c) := ArtinAllFields.Bd.Loc.exact_comb h k 1 1 (by simp)

theorem exact_refl {c} : S.IsExact (c - c) := ⟨0, ⟨rfl, fun _ _ => .zero, by simp, by simp⟩, by simp⟩

theorem exact_two {S' : Site V' X A} {c c'} (f : Bool → V → V') (k : S'.IsCocycle g c) (e : S'.IsExact (c - c')) (all : ∀ s, S'.allowed s) (dom : S.dom = S'.dom)
    (supp : ∀ s (r : List (V × Bool)), (∀ v ∈ r, v.1 ∈ s) → S'.supp (r.map fun v => f v.2 v.1) ⊆ S.supp s)
    (sym : ∀ g ∈ S.sym, ∃ u, (u, g.2) ∈ S'.sym ∧ ∀ b v, f b (g.1 v) = u (f b v)) : S.IsExact ((fun s => c (s.map (f true))) - fun s => c' (s.map (f false))) := by
  refine exact_trans (b := fun s => c (s.map (f false))) ?_ (ArtinAllFields.Bd.Loc.exact_pull (f := f false) ⟨.id, dom.le, fun _ => all _,
    fun {s} _ _ z m => supp s (s.map (·, false)) (by simp) (by rwa [List.map_map]), fun g m => (sym g m).elim fun u h => ⟨_, h.1, rfl, fun _ => rfl, h.2 _⟩⟩ e)
  have := ArtinAllFields.Bd.Loc.exact_prism (S := S) (c := fun r => c (r.map fun v => f v.2 v.1)) (fun _ => dom ▸ k.dist _ (all _))
    (fun r U t => (cob_map _ (c · U) r).symm.trans (k.closed _ U (all _) (dom ▸ t))) (fun s r U _ le t j => k.supp _ U (all _) (dom ▸ t) (j.mono_right (supp s r le)))
    fun g m _ r U _ _ t => (sym g m).elim fun u h => by
      simpa only [List.map_map, comp_def, Prod.map, id, h.2] using k.sym _ h.1 (r.map fun v => f v.2 v.1) U (all _) (dom ▸ t)
  simp only [List.map_map] at this; exact this

theorem fam_exact {S' : Site V Y A} {T} {c c' : List V → Set Y → A} (h : IsFam S S' id T) (cl : ∀ s U y, S.allowed s → IsTest S.dom U → cob (T · U y) s = 0)
    (z : ∀ s : List V, c s (∅ : Set Y) = (0 : A)) (e : S'.IsExact (c - c')) : S.IsExact (cup g (fun s => integ (c s)) T - cup g (fun s => integ (c' s)) T) := by
  obtain ⟨k, hk, e⟩ := e
  refine ⟨_, h.cochain (g := g) hk, fun s U a t => .trans ?_ (h.of_cob cl hk e a t)⟩
  have al {t} (le : t ⊆ s.take (s.length - g)) : S'.allowed t := by simpa using (h.face a (List.Subset.trans le (List.take_subset ..))).2
  simp only [cupIntegral, List.map_id]
  refine (integ_sub_left (z _) ?_ ((h.ker _).sch U t)).symm
  simpa [z] using (e _ ∅ (al fun _ => id) .empty).trans (cob_congr fun t le _ => (hk.dist t (al le)).empty)

def pr (μ : Set X → A) (ν : Set Y → A) (W : Set (X × Y)) : A := integ μ fun x => ν {y | (x, y) ∈ W}

def opCup (g : ℕ) (c : List V → Set X → A) (c' : List V' → Set Y → A) (s : List (V × V')) (W : Set (X × Y)) : A :=
  cupIntegral g Prod.fst c' (slices c) (s.map Prod.swap) (Prod.swap ⁻¹' W)

def Homeos (S : Site V X A) : Prop := ∀ g ∈ S.sym, ∃ e : X ≃ₜ X, ⇑e = g.2.1 ∧ MapsTo e S.dom S.dom

variable {S' : Site V' Y A}

theorem Homeos.both (h : Homeos S) (k : Homeos S') : Homeos (both S S') := by
  rintro _ ⟨a, m, b, n, rfl⟩
  obtain ⟨⟨e, E, m⟩, e', E', n⟩ := And.intro (h a m) (k b n)
  exact ⟨e.prodCongr e', congrArg₂ Prod.map E E', m.prodMap n⟩

variable [T2Space X] [T2Space Y]

theorem isDist_prod_pr (d : IsDist O μ) (d' : IsDist O' ν) : IsDist (O ×ˢ O') (pr μ ν) := (isKer_prod d' O).bind d

theorem pr_prod_eq_mul (d : IsDist O μ) (d' : IsDist O' ν) (U U') : pr μ ν (U ×ˢ U') = μ U * ν U' :=
  .trans (congrArg (integ μ) (funext fun y => by by_cases m : y ∈ U <;> simp [m, d'.empty])) (integ_ite d.empty U (ν U'))

variable [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

theorem pr_swap (d : IsDist O μ) (d' : IsDist O' ν) {W} (t : IsTest (O ×ˢ O') W) : pr ν μ (Prod.swap ⁻¹' W) = pr μ ν W := by
  rw [← image_swap_eq_preimage_swap]
  exact ((isDist_prod_pr d' d).image (O := O ×ˢ O') (.prodComm X Y) fun _ => And.symm).ext_prod (isDist_prod_pr d d') t fun U U' _ _ _ => by simp [pr_prod_eq_mul d d', pr_prod_eq_mul d' d, mul_comm]

theorem cup_comm (h : IsFull S) (h' : IsFull S') (o : Homeos S) (o' : Homeos S') {c c'} (k : S.IsCocycle g c) (k' : S'.IsCocycle g' c') (ev : Even (g * g')) :
    (both S S').IsExact (cupIntegral g' Prod.fst c (slices c') - opCup g c c') := by
  have d (s) := k.dist s (h.all s)
  have d' (s) := k'.dist s (h'.all s)
  let m (t u : List (V × V')) := pr (c (t.map Prod.fst)) (c' (u.map Prod.snd))
  have D (t u) : IsDist (S.dom ×ˢ S'.dom) (m t u) := isDist_prod_pr (d _) (d' _)
  have R (t u U U') : m t u (U ×ˢ U') = c (t.map Prod.fst) U * c' (u.map Prod.snd) U' := pr_prod_eq_mul (d _) (d' _) U U'
  obtain ⟨z, hz⟩ := exists_cupOne g g'
  simp only [ev.neg_one_pow, one_smul] at hz
  let F (W n) (v : Fin n → V × V') := (if n = g + g' then z n else 0).sum fun f n => n • m (.ofFn (v ∘ f.1)) (.ofFn (v ∘ f.2)) W
  refine ⟨fun s W => F W _ s.get, ⟨funext fun _ => Finset.sum_eq_zero fun f _ => (f.1 0).elim0, fun s _ => .sum fun f _ => (D _ _).smul _,
    fun s W _ t j => Finset.sum_eq_zero fun f _ => smul_eq_zero_of_right _ ((D _ _).ext_prod .zero t fun U U' a b le => ?_), fun x hx s W _ t => ?_⟩, fun s W _ t => ?_⟩
  · rw [R]
    obtain j | j := disjoint_prod.1 (j.mono_left le)
    · exact mul_eq_zero_of_left (k.supp _ U (h.all _) a (j.mono_right (h.supp (List.map_subset _ (Swap.sub_get _))))) _
    · exact mul_eq_zero_of_right _ (k'.supp _ U' (h'.all _) b (j.mono_right (h'.supp (List.map_subset _ (Swap.sub_get _)))))
  · have key (r u : List _) : x.2.2 * m (r.map x.1) (u.map x.1) (x.2.1 '' W) = m r u W := by
      obtain ⟨e, E, mp⟩ := o.both o' x hx
      rw [← E]
      refine (((D _ _).image e mp).const_mul _).ext_prod (D r u) t fun U U' a b _ => ?_
      obtain ⟨x, hx, y, hy, rfl⟩ := hx
      rw [R, ← k.sym x hx _ U (h.all _) a, ← k'.sym y hy _ U' (h'.all _) b, E]
      simp only [prodMap_image_prod, R, List.map_map]; exact mul_mul_mul_comm ..
    rw [Swap.get_map (F _)]
    refine (Finsupp.mul_sum ..).trans (Finsupp.sum_congr fun f _ => ?_)
    rw [mul_smul_comm, ← key, List.map_ofFn, List.map_ofFn]; rfl
  have op : opCup g c c' s W = aw g (flip (m · · W)) s := .trans (by
    simp only [opCup, cupIntegral, cup]; unfold slices; simp only [List.length_map, ← List.map_take, ← List.map_drop, List.map_map]; rfl) (pr_swap (d _) (d' _) t)
  by_cases l : s.length = g + g' + 1
  · rw [Pi.sub_apply, Pi.sub_apply, op]
    refine (hz _ A (m · · W) s l (fun r _ u _ _ _ => ?_) fun r _ u _ _ _ => ?_).trans (cob_congr fun r _ e => by simp only [F, if_pos (show r.length = g + g' by omega)])
    · refine (IsDist.cob fun r _ => D r u).ext_prod .zero t fun U U' a _ _ => ?_
      simp only [R, mul_comm (c _ _), cob_mul, ← cob_map Prod.fst (c · U), k.closed _ U (h.all _) a, mul_zero]
    · refine (IsDist.cob fun u _ => D r u).ext_prod .zero t fun U U' _ a _ => ?_
      simp only [R, cob_mul, ← cob_map Prod.snd (c' · U'), k'.closed _ U' (h'.all _) a, mul_zero]
  · rw [cob_congr (c' := fun _ => 0) fun r _ e => by simp [F, show r.length ≠ g + g' by omega]]
    simp only [Pi.sub_apply, opCup, cupIntegral, cup]
    rw [k.deg _ (by simp; omega), k'.deg _ (by simp; omega)]; simp

end ArtinAllFields.EF.Op.KernelFaceBaseChange
