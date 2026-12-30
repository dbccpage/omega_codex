import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.InfiniteModules
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.SelmerAnnihilator
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LocalInvariant
namespace ArtinAllFields.EF.Sha
open ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Function Gal.Framed Filter IsLocalRing
open LocalPair (Killed LG incl)
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ ι A B M M' : Type} [Fintype σ] {v : σ → Place p} {Z : Set σ}
  [CommRing A] [CommRing B] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] [Fintype ι] [DecidableEq ι] {ρ : MatRep K.toSubgroup ι A}
  {π : Representation A K.toSubgroup M} {k : A}

variable (S v Z π) in
structure IsLocallyTrivialisedCocycle (c : K.toSubgroup → K.toSubgroup → M) (t : σ → K.toSubgroup → M) (x y : σ → M) : Prop where
  cont : IsCont A fun g : K.toSubgroup × K.toSubgroup => c g.1 g.2
  rel : ∀ a b d, c (a * b) d + c a b = π a (c b d) + c a (b * d)
  unr : ∀ a b, ∀ j ∈ inertiaOff K.toSubgroup S, c (a * j) b = c a b ∧ c a (b * j) = c a b
  tcont : ∀ i, IsCont A fun g : LG K (v i) => t i (incl _ g)
  loc : ∀ i, (∀ a b : K.toSubgroup, ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = π a (t i b) - t i (a * b) + t i a) ∨
    i ∉ Z ∧ ∃ τ φ : K.toSubgroup, Marked.IsDeep ⟨v i, τ, φ⟩ K ∧ c τ φ - c φ τ = (π τ (x i) - x i) + (π φ (y i) - y i)

variable (S v Z π k) in
structure Solves (c : K.toSubgroup → K.toSubgroup → M) (t : σ → K.toSubgroup → M) (u : K.toSubgroup → M) (m : σ → M) : Prop where
  cont : IsCont A u
  unr : ∀ a, ∀ j ∈ inertiaOff K.toSubgroup S, u (a * j) = u a
  rel : ∀ a b, k • c a b = π a (u b) - u (a * b) + u a
  loc : ∀ i ∈ Z, ∀ g : K.toSubgroup, ↑g ∈ (v i).D → k • t i g - u g = π g (m i) - m i

theorem IsLocallyTrivialisedCocycle.map {c t x y} (h : IsLocallyTrivialisedCocycle S v Z (ρ.tensor M) c t x y) (f : M →ₗ[A] M') : IsLocallyTrivialisedCocycle S v Z (ρ.tensor M') (fun a b => f.compLeft ι (c a b))
    (fun i a => f.compLeft ι (t i a)) (fun i => f.compLeft ι (x i)) fun i => f.compLeft ι (y i) := by
  refine ⟨h.cont.map _, fun a b d => ?_, fun a b j m => by simp only [h.unr a b j m, and_self], fun i => (h.tcont i).map _,
    fun i => (h.loc i).imp (fun e a b x y => ?_) fun ⟨n, τ, φ, d, e⟩ => ⟨n, τ, φ, d, ?_⟩⟩ <;> simp only [← map_tensor, ← map_add, ← map_sub]
  exacts [by rw [h.rel], by rw [e a b x y], by rw [e]]

theorem Solves.map {c t u m} (h : Solves S v Z (ρ.tensor M) k c t u m) (f : M →ₗ[A] M') : Solves S v Z (ρ.tensor M') k (fun a b => f.compLeft ι (c a b))
    (fun i a => f.compLeft ι (t i a)) (fun g => f.compLeft ι (u g)) fun i => f.compLeft ι (m i) := by
  refine ⟨h.cont.map _, fun a j m => by rw [h.unr a j m], fun a b => ?_, fun i z g d => ?_⟩ <;> simp only [← map_tensor, ← map_add, ← map_sub, ← map_smul]
  exacts [by rw [h.rel], by rw [h.loc i z g d]]

theorem exists_affine (q : M' →ₗ[A] M) (c t) : ∃ s : AffineSubspace A ((K.toSubgroup → M') × (σ → M')),
    ∀ x, x ∈ s ↔ Solves S v Z π k c t (fun g => q (x.1 g)) fun i => q (x.2 i) := by
  refine ⟨⟨{x | Solves S v Z π k c t (fun g => q (x.1 g)) fun i => q (x.2 i)}, fun r x y z a b d => ?_⟩, fun _ => .rfl⟩
  show Solves S v Z π k c t (fun g => q (r • (x.1 g - y.1 g) + z.1 g)) fun g => q (r • (x.2 g - y.2 g) + z.2 g)
  constructor <;> simp only [map_add, map_smul, map_sub]
  · exact ((a.cont.sub b.cont).const_smul r).add d.cont
  · intro g j m; rw [a.unr g j m, b.unr g j m, d.unr g j m]
  · intro g h; linear_combination (norm := module) r • a.rel g h - r • b.rel g h + d.rel g h
  · intro i z g h; linear_combination (norm := module) r • a.loc i z g h - r • b.loc i z g h + d.loc i z g h

theorem Solves.sub {c t x y m n} (a : Solves S v Z π k c t x m) (b : Solves S v Z π k c t y n) : IsContCocycle A π (inertiaOff K.toSubgroup S) fun g => x g - y g := by
  have mul (g h) : x (g * h) - y (g * h) = x g - y g + π g (x h - y h) := by rw [map_sub]; linear_combination (norm := abel) a.rel g h - b.rel g h
  refine ⟨mul, a.cont.sub b.cont, fun g m => ?_⟩
  have := mul 1 g
  rwa [a.unr 1 g m, b.unr 1 g m, map_one, left_eq_add] at this

variable [IsCNL A]

theorem Kills.tate [IsCNL B] (h : Kills S v Z (ρ.tate A) k) (hρ : ρ.IsRep A S) (φ : A →+* B) [l : IsLocalHom φ] : Kills S v Z ((ρ.map φ).tate B) (φ k) := by
  let _ := φ.toAlgebra
  have : IsLocalHom (algebraMap A B) := l
  rw [show (ρ.map φ).tate B = _ from ((hρ.base B).tate_extend B).trans (MatRep.tate_base B)]
  exact h.map φ

variable (A M) in
theorem isArtinian_quot [Module.Finite A M] (n) : IsArtinian A (M ⧸ Model.fil A M n) := by
  have : Ring.KrullDimLE 0 (A ⧸ Ring.jacobson A ^ n) := Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2 fun J h => by
    have q := h.1.1
    rw [← (maximalIdeal.isMaximal A).eq_of_le q.ne_top (ringJacobson_eq_maximalIdeal A ▸ q.le_of_pow_le h.1.2)]; infer_instance
  have := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero (R := A ⧸ Ring.jacobson A ^ n)
  exact isArtinian_of_surjective_algebraMap (R := A ⧸ Ring.jacobson A ^ n) Ideal.Quotient.mk_surjective

variable (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v) (hρ : ρ.IsRep A S) (kill : Kills S v Z (ρ.tate A) k)
include hK hS hv hρ kill

theorem IsLocallyTrivialisedCocycle.killed {c t x y} (h : IsLocallyTrivialisedCocycle S v Z (ρ.tensor M) c t x y) (d : Killed A M) : ∃ u m, Solves S v Z (ρ.tensor M) k c t u m := by
  have d' : Killed A (ι → M) := d.imp fun n h r m x => funext fun i => h r m _
  have pt := d'.tors hρ.p_mem
  obtain ⟨n, tors⟩ := id pt
  have sρ : IsLocallyConstantOfLevel S (ρ.tensor M) := by
    obtain ⟨e, d⟩ := d
    rw [ringJacobson_eq_maximalIdeal] at d
    refine smooth_of_trivial_on_inertiaOff _ ((MatRep.cont_iff.1 hρ.cont e).mono fun g h => LinearMap.ext fun x => .trans ?_ (matVec_one (R := A) x))
      fun g h => LinearMap.ext fun x => by simp [hρ.unr g h]
    exact funext fun i => Finset.sum_congr rfl fun j _ => sub_eq_zero.1 ((sub_smul _ _ _).symm.trans (d _ (h i j) _))
  have sc : Sm₂ S c :=
    ⟨(Selmer.uniform_right (d'.const h.cont)).imp fun U e u m a => funext fun b => m.elim (e u · a b) fun m => (h.unr a b u m).1,
    (Selmer.uniform_right ((d'.const h.cont).comp_continuous continuous_swap)).imp fun U e u m a => funext fun b => m.elim (e u · a b) fun m => (h.unr b a u m).2⟩
  have hc (H) : c ∈ Z2 (ρ.tensor M) H := ⟨sc.smoothOn _, fun a b d _ _ _ => h.rel a b d⟩
  have this (i) : ∃ T, SmoothOn (v i).D T ∧ (∀ a b : K.toSubgroup, ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = ρ.tensor M a (T b) - T (a * b) + T a) ∧ (i ∈ Z → T = t i) := by
    obtain e | ⟨z, τ, φ, q, e⟩ := h.loc i
    · refine ⟨t i, (LocalPair.smoothOn_toLoc (d'.const (h.tcont i))).imp fun U e a b ha hb m => ?_, e, fun _ => rfl⟩
      obtain ⟨a, rfl⟩ := LocalPair.exists_incl ha
      obtain ⟨b, rfl⟩ := LocalPair.exists_incl hb
      simpa only [← map_mul, LocalPair.toLoc_incl] using e _ _ ha hb m
    obtain ⟨T, a, b⟩ := (trace_eq_zero_iff sρ.smooth pt (hc (v i).D)).1 <| by
      obtain ⟨u, hu⟩ := AppS.inv_deep q
      have o (g : K.toSubgroup) (h : ↑g ∈ (v i).D) (m) : (coinvRel (ρ.tensor M) (v i)).mkQ (ρ.tensor M g m - m) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨g, m, h, by rw [mem_epsKer.1 (q.deep.2 ⟨h, g.2⟩), Units.val_one, pmul_one pt]⟩)
      refine (hu _ _ _ (isTwist_twist _ _) _ (PoitouTate₃.z2_mkQ pt (hc _))).trans ?_
      rw [← map_sub, e, map_add, o τ ((v i).I_le_D q.isTau.1.1), o φ q.isFrob.mem_D, add_zero, map_zero]
    exact ⟨T, a, b, z.elim⟩
  choose T sT dT eT using this
  obtain ⟨u, su, du, loc⟩ := solve_disc (Z := Z) sρ tors hK hS hv (LinearMap.lsmul A _ k).toAddMonoidHom (fun g m => (map_smul (ρ.tensor M g) k m).symm) (by
    obtain ⟨X, _, _, f, sm⟩ : ∃ (X : Type) (_ : AddCommGroup X) (_ : Module A X) (f : X ≃+ (M →+ ZMod (p ^ n))), ∀ (a : A) x m, f (a • x) m = f x (a • m) := by
      let _ : SMul A (M →+ ZMod (p ^ n)) := ⟨fun a f => f.comp (LinearMap.lsmul A M a).toAddMonoidHom⟩
      have e (a : A) (f : M →+ ZMod (p ^ n)) (m) : (a • f) m = f (a • m) := rfl
      exact ⟨M →+ ZMod (p ^ n), inferInstance, .ofMinimalAxioms (fun _ _ _ => rfl) (fun _ _ _ => by ext; simp [e, add_smul])
        (fun a b _ => by ext; simp [e, smul_smul, mul_comm]) (fun _ => by ext; simp [e]), .refl _, fun _ _ _ => rfl⟩
    obtain ⟨e, he⟩ : ∃ e : (ι → X) ≃+ ((ι → M) →+ ZMod (p ^ n)), ∀ x m, e x m = ∑ i, f (x i) (m i) :=
      ⟨(AddEquiv.piCongrRight fun _ => f).trans (Pi.addMonoidHomAddEquiv _ _).symm, fun x m => by simp [Pi.addMonoidHomAddEquiv]⟩
    have eq (g x m) : e ((ρ.tate A).tensor X g x) (ρ.tensor M g m) = pmul (eps p g : ℤ_[p]) (e x m) := by
      obtain ⟨ψ⟩ := padicHom_nonempty hρ.p_mem
      obtain ⟨m, rfl⟩ := ((ρ.tensor M).apply_bijective g⁻¹).2 m
      rw [← map_pmul pt (.zmod n), d'.pmul hρ.p_mem ψ, Representation.self_inv_apply, he, he]
      simp only [MatRep.tensor_apply, mvec, MatRep.tate_apply, epsChar_eq hρ.p_mem ψ, Pi.smul_apply, Finset.smul_sum, map_sum, AddMonoidHom.finset_sum_apply, sm, smul_smul]
      exact Finset.sum_comm
    have ext (g) {x y} (h : ∀ m, e x (ρ.tensor M g m) = e y (ρ.tensor M g m)) : x = y :=
      e.injective (AddMonoidHom.ext (((ρ.tensor M).apply_bijective g).2.forall.2 h))
    intro y sy co l
    have z : (fun g => e.symm (y g)) ∈ Z1 ((ρ.tate A).tensor X) ⊤ := ⟨(sy.comp _).smoothOn _, fun a b _ _ => ext a fun m => by
      simp only [map_add, AddMonoidHom.add_apply, eq, e.apply_symm_apply, co]⟩
    obtain ⟨b, hb⟩ := kill X _ ⟨z, fun w a g b => by simpa only [← sy.unr ⟨w, a, b⟩ 1, one_mul] using Z1.map_one z⟩ fun i h =>
      let ⟨b, h⟩ := l i h; ⟨e.symm b, fun g d => ext g fun m => by simpa only [map_sub, AddMonoidHom.sub_apply, eq, e.apply_symm_apply] using h g d m⟩
    refine ⟨e b, fun g d m => ?_⟩
    rw [← eq, ← AddMonoidHom.sub_apply, ← map_sub, ← hb g d]
    obtain ⟨x, hx⟩ := e.surjective (y g)
    simp [← hx, he, sm]) (hc _) sc T sT dT
  choose! m hm using loc
  exact ⟨u, m, .of_isLocallyConstant su.isLocallyConstant, fun a j h => su.unr h a, du, fun i z => eT i z ▸ hm i z⟩

theorem IsLocallyTrivialisedCocycle.finite [Module.Finite A M] {c t x y} (h : IsLocallyTrivialisedCocycle S v Z (ρ.tensor M) c t x y) : ∃ u m, Solves S v Z (ρ.tensor M) k c t u m := by
  let q (n) := (Model.fil A M n).mkQ.compLeft ι
  let P (n) (u : K.toSubgroup → ι → M) (m : σ → ι → M) :=
    Solves S v Z (ρ.tensor _) k (fun a b => q n (c a b)) (fun i a => q n (t i a)) (fun a => q n (u a)) fun i => q n (m i)
  obtain ⟨s, hs⟩ : ∃ s : ℕ → AffineSubspace A ((K.toSubgroup → ι → M) × (σ → ι → M)), ∀ n x, x ∈ s n ↔ P n x.1 x.2 := by
    choose s hs using fun n => exists_affine (S := S) (v := v) (Z := Z) (π := ρ.tensor _) (k := k) (q n) (fun a b => q n (c a b)) fun i a => q n (t i a)
    exact ⟨s, hs⟩
  obtain ⟨z, hz⟩ := mittag (F := fun n => (K.toSubgroup → ι → M ⧸ Model.fil A M n) × (σ → ι → M ⧸ Model.fil A M n))
    (fun n => ((q n).compLeft K.toSubgroup).prodMap ((q n).compLeft σ)) s
    (fun m n l x h => (hs m x).2 (Solves.map ((hs n x).1 h) (Submodule.factor (Model.fil_anti l)) :))
    (fun n => by
      obtain ⟨u, m, w⟩ := (h.map (Model.fil A M n).mkQ).killed hK hS hv hρ kill (LocalPair.killed_quot n)
      have o : Surjective (q n) := (Submodule.mkQ_surjective _).comp_left
      obtain ⟨u, rfl⟩ := o.comp_left u
      obtain ⟨m, rfl⟩ := o.comp_left m
      exact ⟨(u, m), (hs _ _).2 w⟩)
    fun n => by
      have := isArtinian_quot A M n
      obtain ⟨_, _, D, u, -, pr, -⟩ := hρ.exists_presents_Z1 hK hS
      have := isArtinian_of_linearEquiv (pr.equiv (M ⧸ Model.fil A M n))
      exact ⟨LinearMap.range ((ρ.Z1 A S (M ⧸ Model.fil A M n)).subtype.prodMap .id), inferInstance,
        fun x a y b => ⟨(⟨fun g => q n (x.1 g) - q n (y.1 g), (Solves.sub ((hs n x).1 a) ((hs n y).1 b) :)⟩, fun i => q n (x.2 i - y.2 i)), rfl⟩⟩
  have lim (x : ℕ → ι → M) (h : ∀ n, q n (x (n + 1)) = q n (x n)) : ∃ y, ∀ n, q n (x n) = q n y := by
    choose y e using fun i => Model.fil_complete (A := A) (x · i) fun m n l => by
      induction n, l using Nat.le_induction with
      | base => simp
      | succ n l ih => simpa using sub_mem ih (Model.fil_anti l ((Submodule.Quotient.eq _).1 (congrFun (h n) i)))
    exact ⟨y, fun n => funext fun i => (Submodule.Quotient.eq _).2 (e i n)⟩
  choose u hu using fun g => lim (fun n => (z n).1 g) fun n => congr($((hz n).2).1 g)
  choose m hm using fun g => lim (fun n => (z n).2 g) fun n => congr($((hz n).2).2 g)
  have s (n) : P n u m := by simp only [P, ← hu, ← hm]; exact (hs _ _).1 (hz n).1
  have ext {x y} (h : ∀ n, q n x = q n y) : x = y :=
    funext fun i => sub_eq_zero.1 (IsCont.krull (A := A) Module.Finite.fg_top fun n => (Submodule.Quotient.eq _).1 (congrFun (h n) i))
  refine ⟨u, m, .pi fun i => isCont_iff_of_finite.2 fun n g => ?_, fun a j h => ext fun n => (s n).unr a j h, fun a b => ext fun n => ?_, fun i z g h => ext fun n => ?_⟩
  · exact (((LocalPair.killed_quot n).const ((s n).cont.apply i)).eventually_eq g).mono fun _ => (Submodule.Quotient.eq _).1
  · simpa only [q, map_add, map_sub, map_smul, map_tensor] using (s n).rel a b
  · simpa only [q, map_add, map_sub, map_smul, map_tensor] using (s n).loc i z g h

theorem IsLocallyTrivialisedCocycle.solve {c t x y} (h : IsLocallyTrivialisedCocycle S v Z (ρ.tensor M) c t x y) : ∃ u m, Solves S v Z (ρ.tensor M) k c t u m := by
  obtain ⟨Q, r, _, hr⟩ := exists_retract ((h.cont.fg_span.sup (Submodule.fg_iSup _ fun i => (h.tcont i).fg_span)).sup
    (Submodule.fg_span (Set.finite_range (Sum.elim x y))))
  have rc (a b) := hr (c a b) (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨(a, b), rfl⟩)))
  have rt (i) (a : K.toSubgroup) (m : ↑a ∈ (v i).D) :=
    hr (t i a) (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨⟨a, m, a.2⟩, rfl⟩))))
  have rx (i) := hr (x i) (Submodule.mem_sup_right (Submodule.subset_span ⟨.inl i, rfl⟩))
  have ry (i) := hr (y i) (Submodule.mem_sup_right (Submodule.subset_span ⟨.inr i, rfl⟩))
  have inj : Injective (Q.subtype.compLeft ι) := Q.injective_subtype.comp_left
  obtain ⟨u, m, s⟩ := IsLocallyTrivialisedCocycle.finite hK hS hv hρ kill (c := fun a b => r (c a b)) (t := fun i a => r (t i a)) (x := fun i => r (x i)) (y := fun i => r (y i))
    ⟨.of_injective _ inj (by simpa only [rc] using h.cont), fun a b d => inj (by simpa only [map_add, map_tensor, rc] using h.rel a b d),
      fun a b j m => by simp only [h.unr a b j m, and_self], fun i => .of_injective _ inj ((h.tcont i).congr fun g => (rt i _ g.2.1).symm),
      fun i => (h.loc i).imp (fun e a b x y => inj (by simpa only [map_add, map_sub, map_tensor, rc, rt i a x, rt i b y, rt i (a * b) (mul_mem x y)] using e a b x y))
        fun ⟨n, τ, φ, d, e⟩ => ⟨n, τ, φ, d, inj (by simpa only [map_add, map_sub, map_tensor, rc, rx, ry] using e)⟩⟩
  have s := s.map Q.subtype
  exact ⟨_, fun i => Q.subtype.compLeft ι (m i), s.cont, s.unr, by simpa only [rc] using s.rel, fun i z g d => by simpa only [rt i g d] using s.loc i z g d⟩

end ArtinAllFields.EF.Sha
