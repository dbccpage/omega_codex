import Gln.GaussianModel.Cohomology.Classes.Product.ExternalProduct
import Gln.GaussianModel.Cohomology.Classes.Product.Sites

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Filter GaussianFoundations GaussianFoundations.Laurent

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R S Λ Λ' N : Type} [OpField R] [Algebra k R] [OpField S]
  [Ring Λ] [Algebra k Λ] [Norm Λ] [Neumann Λ] [Ring Λ'] [Algebra k Λ'] [Norm Λ'] [Neumann Λ'] [Ring N] [Algebra k N] [Norm N] [Neumann N]

theorem box_of_conjugate {P Q : Pairing k Λ Λ' N} (c : Conjugate (Sum.elim P.left P.right) (Sum.elim Q.left Q.right)) :
    ∀ (x : ClassSpace X Λ) (y : ClassSpace Y Λ'), box P x y = box Q x y := eq_of_pairs 0 0 fun E F r r' s t => by
  obtain ⟨_, B⟩ := Pairing.exists_boxes_outer E F
  rw [box_cl P s t, box_cl Q s t]
  refine ((B.like_box.regularFrom (Pairing.regularFrom_box _ X.polarises_pol X.generated_pol Y.polarises_pol Y.generated_pol r r')).like_of_conjugate
    (X.polarises_pol.prod Y.polarises_pol) (φ := P.both) (ψ := Q.both) fun s => ?_).cl
  have key (z) : ∀ᶠ t : Finset (Λ ⊕ Λ') in atTop, ∀ θ, (∀ x ∈ t, θ * Sum.elim P.left P.right x = Sum.elim Q.left Q.right x * θ) →
      SemiconjBy θ (P.both z) (Q.both z) := z.inductionOn
    (fun a b => ((eventually_ge_atTop {.inl a}).and (eventually_ge_atTop {.inr b})).mono fun t l θ h =>
      .mul_right (h (.inl a) (Finset.singleton_subset_iff.1 l.1)) (h (.inr b) (Finset.singleton_subset_iff.1 l.2)))
    fun _ _ a b => (a.and b).mono fun t l θ h => by rw [map_add, map_add]; exact (l.1 θ h).add_right (l.2 θ h)
  obtain ⟨t, h⟩ := ((eventually_all_finset s).2 fun z _ => key z).exists
  exact (c t).imp fun θ => And.imp_right fun e z m => h z m θ e

theorem exists_copyAlong (e : Site ↪ Site) (x : R) : ∃ (T : Set Site) (g : Laurent.Sym), Laurent.Lies T x ∧ ∀ s ∈ T, g s = e s :=
  let ⟨T, _, c, l⟩ := (OpField.lies x).exists_countable; let ⟨g, h⟩ := Site.exists_extend c e.injective.injOn; ⟨T, g, l, h⟩

theorem copyAlong_twice (e e' : Site ↪ Site) (x : R) : copyAlong e (copyAlong e' x) = copyAlong (e'.trans e) x := by
  obtain ⟨T, _, c, l⟩ := (OpField.lies x).exists_countable
  obtain ⟨g, h⟩ := Site.exists_extend c e'.injective.injOn
  obtain ⟨g', h'⟩ := Site.exists_extend (c.image g) e.injective.injOn
  rw [copyAlong_eq l h, copyAlong_eq (l.image g) h', copyAlong_eq (e := e'.trans e) (g := g' * g) l fun s m => (h' _ ⟨s, m, rfl⟩).trans (congrArg e (h s m)), mul_smul]

theorem apply_copyAlong (φ : R →ₒ S) (e : Site ↪ Site) (x : R) : φ (copyAlong e x) = copyAlong e (φ x) := by
  obtain ⟨T, g, l, h⟩ := exists_copyAlong e x
  rw [copyAlong_eq l h, copyAlong_eq (φ.lies_iff.2 l) h, map_smul]

@[simp] theorem map_copyAlg (e : Site ↪ Site) (x : ClassSpace X R) : map (copyAlg k R e) x = x := by
  refine (map_of_conjugate (.of_copy fun s => ?_) x).symm.trans (map_id x)
  obtain ⟨T, _, c, l⟩ := (lies_pi.2 fun x : s => OpField.lies x.1).exists_countable
  exact (Site.exists_extend c e.injective.injOn).imp fun g h x m => copyAlong_eq (l.apply ⟨x, m⟩) h

scoped notation:70 x:71 " ⊠ " y:70 => box (Pairing.sites _ _) x y

@[simp] theorem map_sites_left (x : ClassSpace X R) : map (Pairing.sites k R).left x = x := map_copyAlg _ x
@[simp] theorem map_sites_right (x : ClassSpace X R) : map (Pairing.sites k R).right x = x := map_copyAlg _ x

omit [Algebra k R] in
theorem conjugate_of_lies {α β : Type} {u : α → R} {v : β → R} {A B} (d : Disjoint A B) (a : ∀ r, Laurent.Lies A (u r)) (b : ∀ r, Laurent.Lies B (v r)) :
    Conjugate (Sum.elim u v) (Sum.elim (copyAlong TestsBoundedBy.even <| u ·) (copyAlong TestsBoundedBy.odd <| v ·)) := .of_copy fun s => by
  classical
  obtain ⟨T, i, c, l⟩ := (lies_pi.2 fun x : s.toLeft => a x.1).exists_countable
  obtain ⟨T', i', c', l'⟩ := (lies_pi.2 fun x : s.toRight => b x.1).exists_countable
  obtain ⟨g, h⟩ := Site.exists_extend (c.union c') (f := fun s => if s ∈ A then TestsBoundedBy.even s else TestsBoundedBy.odd s) fun _ _ _ _ => by
    dsimp only; split_ifs <;> simp
  exact ⟨g, Sum.forall.2 ⟨fun x m => copyAlong_eq (l.apply ⟨x, by simpa⟩) fun s m => (h s (.inl m)).trans (by simp [i m]),
    fun x m => copyAlong_eq (l'.apply ⟨x, by simpa⟩) fun s m => (h s (.inr m)).trans (by simp [d.notMem_of_mem_right (i' m)])⟩⟩

theorem box_of_lies (P : Pairing k Λ Λ' R) {A B} (d : Disjoint A B) (a : ∀ r, Laurent.Lies A (P.left r)) (b : ∀ r, Laurent.Lies B (P.right r))
    (x : ClassSpace X Λ) (y : ClassSpace Y Λ') : box P x y = map P.left x ⊠ map P.right y :=
  (box_of_conjugate (Q := (Pairing.sites k R).comap P.left P.right) (conjugate_of_lies d a b) x y).trans (box_map ..).symm

theorem box_copies {e e' : Site ↪ Site} (d) (x : ClassSpace X R) (y : ClassSpace Y R) : box (.copies k R e e' d) x y = x ⊠ y := by
  simpa using box_of_lies (.copies k R e e' d) d (lies_copyAlong e) (lies_copyAlong e') x y

theorem box_sites_symm (x : ClassSpace X R) (y : ClassSpace Y R) : box (Pairing.sites k R).symm x y = x ⊠ y := box_copies disjoint_even_odd.symm x y

theorem cross_comm (x : ClassSpace X R) (y : ClassSpace Y R) : pull ((Y.snd X).pair (Y.fst X)) (x ⊠ y) = y ⊠ x := (box_comm ..).trans (box_sites_symm ..)

variable (k R) in
theorem exists_reassociation : ∃ (e e' : Site ↪ Site) (d : _), let P := Pairing.sites k R; let Q := Pairing.copies k R e e' d
    P.left.comp P.left = Q.left ∧ P.left.comp P.right = Q.right.comp P.left ∧ P.right = Q.right.comp P.right := by
  let e := (TestsBoundedBy.halves.symm.toEmbedding.trans (TestsBoundedBy.odd.sumMap (.refl _))).trans TestsBoundedBy.halves.toEmbedding
  have a (s) : e (TestsBoundedBy.even s) = TestsBoundedBy.even (TestsBoundedBy.odd s) := by simp [e, TestsBoundedBy.even]
  have b (s) : e (TestsBoundedBy.odd s) = TestsBoundedBy.odd s := by simp [e, TestsBoundedBy.odd]
  refine ⟨TestsBoundedBy.even.trans TestsBoundedBy.even, e, Set.disjoint_range_iff.2 fun s t => ?_, AlgHom.ext (copyAlong_twice _ _), AlgHom.ext fun x => ?_, AlgHom.ext fun x => ?_⟩
  · obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp [a, b]
  · exact (copyAlong_twice _ _ x).trans ((congrArg (copyAlong · x) (DFunLike.ext _ _ a).symm).trans (copyAlong_twice e TestsBoundedBy.even x).symm)
  · exact (congrArg (copyAlong · x) (DFunLike.ext _ _ b).symm).trans (copyAlong_twice e TestsBoundedBy.odd x).symm

theorem cross_assoc {Z : Variety k} [Z.Projective] (x : ClassSpace X R) (y : ClassSpace Y R) (z : ClassSpace Z R) :
    (x ⊠ y) ⊠ z = pull (((X.fst Y).comp ((X.prod Y).fst Z)).pair ((X.snd Y).prodMap (.id Z))) (x ⊠ y ⊠ z) := by
  obtain ⟨_, _, d, a, b, c⟩ := exists_reassociation k R
  rw [box_assoc _ _ _ _ a b c, box_copies]

theorem change_cross {K : Type} [Field K] [Algebra K S] {X' Y' : Variety K} [X'.Projective] [Y'.Projective] {f : Map X' X} {g : Map Y' Y}
    {p : Map (X'.prod Y') (X.prod Y)} {φ : R →ₒ S} (hf : f.Changes φ.toRingHom) (hg : g.Changes φ.toRingHom) (hp : p.Changes φ.toRingHom)
    (e : (X.fst Y).comp p = f.comp (X'.fst Y')) (e' : (X.snd Y).comp p = g.comp (X'.snd Y')) (x : ClassSpace X R) (y : ClassSpace Y R) :
    change p φ.toRingHom (x ⊠ y) = change f φ.toRingHom x ⊠ change g φ.toRingHom y :=
  change_box (.sites k R) (.sites K S) hf hg hp e e' (apply_copyAlong φ _) (apply_copyAlong φ _) x y

@[simp] theorem map_cross [Algebra k S] (φ : R →ₒ[k] S) (x : ClassSpace X R) (y : ClassSpace Y R) : map φ.alg (x ⊠ y) = map φ.alg x ⊠ map φ.alg y := by
  rw [map_box, box_map, show (Pairing.sites k R).map φ.alg = (Pairing.sites k S).comap φ.alg φ.alg from
    Pairing.ext (AlgHom.ext (apply_copyAlong φ.toOpHom _)) (AlgHom.ext (apply_copyAlong φ.toOpHom _))]

end GaussianCohomology.ClassSpace
