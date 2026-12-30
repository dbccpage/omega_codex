import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.CohomologousCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Stalks
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
variable {p : ℕ} [Fact p.Prime] {R S ι : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {ω : AlexanderSpanierDeRhamCochain p R} {d : ℤ} {r : ℝ}

def Spans (Z : Set (Pt p R)) (d : ℤ) (ω : AlexanderSpanierDeRhamCochain p R) : Prop :=
  ∀ k ≤ d, ∀ φ, deRhamComplex.Closed Z k φ → ∃ c : ℂ_[p], (k < d → c = 0) ∧ deRhamComplex.Exact Z k (φ - c • ω)

theorem spans_point (e : R →ₐ[ℂ_[p]] ℂ_[p]) : Spans {Pt.of e} 0 1 := fun k hk φ h => by
  obtain hk | rfl := hk.lt_or_eq
  · have := h.deg
    rw [isSoft_deRham.deg_neg k hk, AddSubgroup.mem_bot] at this
    exact ⟨0, fun _ => rfl, by simpa [this] using Cx.Exact.zero⟩
  let D : C.Rec.Disc p Empty Unit := ⟨fun _ => Empty.elim, fun _ _ _ => rfl, fun _ i => i.elim, fun _ _ => ⟨(), Subsingleton.elim _ _⟩⟩
  let f : Hol D →ₐ[ℂ_[p]] R := (Algebra.ofId _ _).comp (Hol.ev D ())
  have b := Pt.DenseAt.bij (f := f) (x := .of e) (fun s ε hε => ⟨algebraMap _ _ (e s), 1, by simpa using hε⟩) 0
  have : spec D = {cpt D ()} := eq_singleton_iff_unique_mem.2 ⟨cpt_mem .., fun x hx => Pt.ext fun a => by
    obtain ⟨ρ, -, hx⟩ := mem_iUnion₂.1 hx
    have := x.ev_eq_zero.2 ((hx (a - algebraMap _ _ (Hol.ev D () a)) 0 fun () _ => by simp).antisymm (x.nonneg _))
    rw [map_sub, sub_eq_zero] at this
    rw [← x.norm_ev, this, x.norm_ev, x.const]; rfl⟩
  rw [show (Pt.of e).comap f = cpt D () by ext; simp [f, cpt], ← this] at b
  obtain ⟨a, ha, e1⟩ := b.surj φ h
  obtain ⟨c, e2⟩ : ∃ c : ℂ_[p], deRhamComplex.Exact (spec D) 0 (a - c • 1) := by simpa [AlexanderSpanierDeRhamCochain.topOf, AlexanderSpanierDeRhamCochain.prod] using Top.span D (ω := a) ha
  exact ⟨c, by simp, exact_trans e1 (by simpa using (b.exact _ (isSoft_deRham.closed e2)).2 e2)⟩

theorem Spans.line {t I} (h : Spans Z d ω) (L : IsLine f t Z' Z I) (hr : r ∈ I) : Spans Z' (d + 2) (AlexanderSpanierDeRhamCochain.map f ω * AlexanderSpanierDeRhamCochain.top r t) := fun k hk φ hφ => by
  have b := L.bij_top hr (k - 2)
  rw [sub_add_cancel] at b
  obtain ⟨a, ha, e1⟩ := b.surj φ hφ
  obtain ⟨c, c0, e2⟩ := h _ (by omega) a ha
  exact ⟨c, fun _ => c0 (by omega), exact_trans e1 (by simpa [sub_mul] using (b.exact _ (isSoft_deRham.closed e2)).2 e2)⟩

theorem cohomologous_rim_self (r : ℝ) (a : R) : Coh Z {x | x a = r} 1 (AlexanderSpanierDeRhamCochain.radialCocycle r a) (AlexanderSpanierDeRhamCochain.radialCocycle r a) := .refl (AlexanderSpanierDeRhamCochain.cocycle_rim ..) fun _ _ => AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne
theorem coh_top (h : 0 < r) (a : R) : Coh Z {x | x a = r} 2 (AlexanderSpanierDeRhamCochain.top r a) (AlexanderSpanierDeRhamCochain.top r a) :=
  .refl (AlexanderSpanierDeRhamCochain.top_cocycle h _) fun _ _ n => AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne n) _

theorem Spans.punct {t I} (h : Spans Z d ω) (L : IsLine f t Z' Z I) (hr : r ∈ I) :
    Spans (Z' ∩ {y | 0 < y t}) (d + 1) (AlexanderSpanierDeRhamCochain.map f ω * AlexanderSpanierDeRhamCochain.radialCocycle r t) := fun k hk φ hφ => by
  have key {l a b θ} (ha : deRhamComplex.Closed Z (k - l) a) (e : deRhamComplex.Exact Z (k - l) (a - b)) (hθ : Coh (Z' ∩ {y | 0 < y t}) {y | y t = r} l θ θ) :
      deRhamComplex.Exact (Z' ∩ {y | 0 < y t}) k (AlexanderSpanierDeRhamCochain.map f a * θ - AlexanderSpanierDeRhamCochain.map f b * θ) := by
    obtain ⟨A, hA, cA, H⟩ := Coh.of_exact ha e
    have := ((H.map (f := f) fun y hy => let ⟨r, hr, m⟩ := L.lt y hy.1; (L.proper r hr).maps ⟨hy.1, m.le⟩).mul hθ).cast (sub_add_cancel ..)
    refine Coh.exact (this.mono ?_) ?_ (((L.proper r hr).compact A hA cA).inter_right (isClosed_eq (Pt.continuous_val t) (continuous_const (y := r))))
    exacts [fun y hy m => ⟨⟨⟨hy.1, le_of_eq m.2⟩, m.1⟩, m.2⟩, fun y hy => ⟨hy.1.1.1, (L.pos r hr).trans_eq hy.2.symm⟩]
  obtain ⟨a, b, ha, hb, e⟩ := L.punct_surj hr hφ
  obtain ⟨c, c0, e1⟩ := h _ (by omega) a ha
  obtain ⟨c', c1, e2⟩ := h _ (by omega) b hb
  obtain rfl := c1 (by omega)
  refine ⟨c, fun _ => c0 (by omega), exact_trans e ?_⟩
  simpa [sub_add_eq_add_sub] using (key ha e1 (cohomologous_rim_self r t)).add (key hb e2 (coh_top (L.pos r hr) t))

theorem isProper_inv {g : S →ₐ[ℂ_[p]] R} (hf : MapsTo (Pt.comap f) Z' Z) (hg : MapsTo (Pt.comap g) Z Z')
    (a : ∀ y ∈ Z', (y.comap f).comap g = y) (b : ∀ x ∈ Z, (x.comap g).comap f = x) : IsProper f Z' Z := ⟨hf, fun V hV c => by
  convert c.image (Pt.continuous_comap g)
  refine subset_antisymm (fun y hy => ⟨_, hy.2, a y hy.1⟩) (image_subset_iff.2 fun x hx => ⟨hg (hV hx), ?_⟩)
  rwa [mem_preimage, b x (hV hx)]⟩

variable (P : ι → Prop) [DecidablePred P]
def om (l : List ι) (r : ℝ) (z : ι → R) : AlexanderSpanierDeRhamCochain p R := (l.map fun i => if P i then AlexanderSpanierDeRhamCochain.radialCocycle r (z i) else AlexanderSpanierDeRhamCochain.top r (z i)).prod
def topClassDegree (l : List ι) : ℤ := (l.map fun i => if P i then 1 else 2).sum
def box (l : List ι) : Set (Pt p (MvPolynomial ι ℂ_[p])) := {x | (∀ i ∉ l, x (.X i) = 0) ∧ ∀ i ∈ l, P i → 0 < x (.X i)}

theorem map_omega₂ (l) {z : ι → R} {z'} (h : ∀ i ∈ l, f (z i) = z' i) : AlexanderSpanierDeRhamCochain.map f (om P l r z) = om P l r z' := by
  rw [om, om, map_list_prod, List.map_map]
  exact congrArg _ (List.map_congr_left fun i hi => by simp [apply_ite (AlexanderSpanierDeRhamCochain.map f), h i hi])

variable [Fintype ι]
theorem isCompact_poly (B : ι → ℝ) : IsCompact {x : Pt p (MvPolynomial ι ℂ_[p]) | ∀ i, x (.X i) ≤ B i} := by
  have (a : MvPolynomial ι ℂ_[p]) : ∃ C, ∀ x : Pt p (MvPolynomial ι ℂ_[p]), (∀ i, x (.X i) ≤ B i) → x a ≤ C := by
    induction a using MvPolynomial.induction_on with
    | C c => exact ⟨_, fun x _ => (x.const c).le⟩
    | add a b h k => exact ⟨_, fun x hx => (x.add_le a b).trans (max_le_max (h.choose_spec x hx) (k.choose_spec x hx))⟩
    | mul_X a i h =>
      obtain ⟨C, h⟩ := h
      exact ⟨_, fun x hx => (map_mul ..).trans_le (mul_le_mul (h x hx) (hx i) (x.nonneg _) ((x.nonneg _).trans (h x hx)))⟩
  choose C h using this
  refine (Pt.isCompact_le C).of_isClosed_subset ?_ fun x hx a => h a x hx
  rw [setOf_forall]; exact isClosed_iInter fun i => isClosed_le (Pt.continuous_val _) continuous_const

theorem isClosed_zeros (Q : ι → Prop) (z : ι → R) : IsClosed {x : Pt p R | ∀ i, Q i → x (z i) = 0} := by
  simp only [setOf_forall]; exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (Pt.continuous_val _) continuous_const

theorem isSpace_box (l) : IsSpace (box (p := p) P l) := by
  have : IsSpace (univ : Set (Pt p (MvPolynomial ι ℂ_[p]))) := fun x _ => ⟨_, subset_univ _, isCompact_poly fun i => x (.X i) + 1,
    mem_nhdsWithin_of_mem_nhds (eventually_all.2 fun i => ((Pt.continuous_val _).tendsto x).eventually (ge_mem_nhds (lt_add_one _)))⟩
  refine (this.closedIn ⟨_, isClosed_zeros (· ∉ l) MvPolynomial.X, (univ_inter _).symm⟩).openIn ⟨{x | ∀ i ∈ l, P i → 0 < x (.X i)}, ?_, rfl⟩
  simp only [setOf_forall]
  repeat refine isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt continuous_const (Pt.continuous_val _)

theorem spans_box {l : List ι} (hl : l.Nodup) : Spans (box (p := p) P l) (topClassDegree P l) (om P l 1 MvPolynomial.X) := by
  classical
  induction l using List.reverseRecOn with
  | nil =>
    have : box (p := p) P [] = {.of (MvPolynomial.aeval (0 : ι → ℂ_[p]))} := eq_singleton_iff_unique_mem.2 ⟨by simp [box], fun x hx => by
      have : x.ev = (Algebra.ofId _ _).comp (MvPolynomial.aeval (0 : ι → ℂ_[p])) := by ext i; simpa [Pt.ev_eq_zero] using hx.1 i
      ext a; rw [← x.norm_ev, this]; simp⟩
    rw [this]; exact spans_point _
  | append_singleton l i ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 (List.nodup_append_comm.1 hl)
    have ne j (h : j ∈ l) : j ≠ i := fun e => hi (e ▸ h)
    let R := MvPolynomial ι ℂ_[p]
    let W : Set (Pt p (Polynomial R)) := Pt.comap Polynomial.CAlgHom ⁻¹' box P l ∩ {y | P i → 0 < y .X}
    have L := isLine_affine (isSpace_box (p := p) P l)
    have H : Spans W (topClassDegree P (l ++ [i])) (AlexanderSpanierDeRhamCochain.map Polynomial.CAlgHom (om P l 1 MvPolynomial.X) * om P [i] 1 fun _ => .X) := by
      by_cases h : P i
      · convert (ih hl).punct L (mem_Ioi.2 one_pos) using 1 <;> simp [R, W, topClassDegree, om, h]
      · convert (ih hl).line L (mem_Ioi.2 one_pos) using 1 <;> simp [W, topClassDegree, om, h]
    let α : R →ₐ[ℂ_[p]] Polynomial R := MvPolynomial.aeval fun j => if j = i then .X else .C (.X j)
    let β : Polynomial R →ₐ[ℂ_[p]] R := Polynomial.aevalTower (MvPolynomial.aeval fun j => if j = i then 0 else .X j) (.X i)
    have α1 j : α (.X j) = if j = i then .X else .C (.X j) := MvPolynomial.aeval_X ..
    have β1 j : β (.C (.X j)) = if j = i then 0 else .X j := (Polynomial.aevalTower_C ..).trans (MvPolynomial.aeval_X ..)
    have β2 : β .X = .X i := Polynomial.aevalTower_X ..
    clear_value α β
    have e : β.comp α = .id _ _ := MvPolynomial.algHom_ext fun j => by by_cases h : j = i <;> simp [α1, β1, β2, h] <;> rfl
    have mα : MapsTo (Pt.comap α) W (box P (l ++ [i])) := fun y hy => by
      refine ⟨fun j hj => ?_, fun j hj k => ?_⟩ <;> rw [Pt.comap_apply, α1] <;> split_ifs with h
      exacts [by simp [h] at hj, hy.1.1 j (by simpa [h] using hj), hy.2 (h ▸ k), hy.1.2 j (by simpa [h] using hj) k]
    have mβ : MapsTo (Pt.comap β) (box P (l ++ [i])) W := fun x hx => by
      refine ⟨⟨fun j hj => ?_, fun j hj k => ?_⟩, fun k => ?_⟩
      · show x (β (.C _)) = 0
        rw [β1]; split_ifs with h
        exacts [map_zero x, hx.1 j (by simp [h, hj])]
      · show 0 < x (β (.C _))
        rw [β1, if_neg (ne j hj)]; exact hx.2 j (by simp [hj]) k
      · rw [Pt.comap_apply, β2]; exact hx.2 i (by simp) k
    have a y (hy : y ∈ W) : (y.comap α).comap β = y := by
      have : (y.ev.comp α).comp β = y.ev := Polynomial.algHom_ext' (MvPolynomial.algHom_ext fun j => by
        show y.ev (α (β (.C _))) = y.ev (.C _)
        rw [β1]; split_ifs with h
        · rw [map_zero, map_zero, eq_comm, y.ev_eq_zero, h]; exact hy.1.1 i hi
        · rw [α1, if_neg h]) (by simp [β2, α1])
      simpa only [← Pt.comap_of, Pt.of_ev] using congrArg Pt.of this
    have b (x : Pt p R) (_ : x ∈ box P (l ++ [i])) : (x.comap β).comap α = x := by rw [Pt.comap_comap, e, Pt.comap_id]
    intro k hk φ hφ
    obtain ⟨c, c0, ex⟩ := H k hk _ (hφ.map (isProper_inv mα mβ a b))
    have := ex.map (isProper_inv mβ mα b a)
    rw [map_sub, map_smul, map_mul, AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_map, e, AlexanderSpanierDeRhamCochain.map_id, map_omega₂ P [i] (z' := MvPolynomial.X) (by simpa using β2),
      map_omega₂ P l (f := β.comp _) (z' := MvPolynomial.X) fun j hj => (β1 j).trans (if_neg (ne j hj))] at this
    exact ⟨c, c0, by simpa only [om, List.map_append, List.prod_append] using this⟩
end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
