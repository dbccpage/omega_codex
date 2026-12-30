import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Positive
noncomputable section
namespace ArtinAllFields.EF.MC.BoundaryRing₂
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing
variable (p : ℕ) [Fact p.Prime] (Λ A G : Type) {Λ' A' H K : Type} [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A'] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] [CommGroup K] [TopologicalSpace K]

structure Hull where
  B : Type
  [ring : CommRing B]
  [isCNL : IsCNL B]
  [pc : PComplete p B]
  c : A →+* B
  ι : Iwasawa A G →+* B
  r : B →+ Iwasawa A G
  ℓ : Λ → B →+ A
  ι_alg : ∀ a, ι (algebraMap A _ a) = c a
  r_ι : ∀ x, r (ι x) = x
  unit : ∀ x, IsPrimitive x → IsUnit (ι x)
  mem : ∀ (J : Ideal A) z, z ∈ J.map c ↔ ∀ k, ℓ k z ∈ J
  r_mem : ∀ J : Ideal A, ∀ z ∈ J.map c, r z ∈ J.map (algebraMap A _)
attribute [instance] Hull.ring Hull.isCNL Hull.pc

def HasHull : Prop := ∃ (Λ : Type) (X : ∀ (A : Type) [CommRing A] [IsCNL A] [PComplete p A], Hull p Λ A G),
  ∀ {A A' : Type} [CommRing A] [IsCNL A] [PComplete p A] [CommRing A'] [IsCNL A'] [PComplete p A'] (f : A →+* A'), IsLocalHom f → ∃ g : (X A).B →+* (X A').B, IsLocalHom g ∧
    (∀ x, g ((X A).ι x) = (X A').ι (mapCoeff G f x)) ∧ (∀ z, (X A').r (g z) = mapCoeff G f ((X A).r z)) ∧ ∀ k z, (X A').ℓ k (g z) = f ((X A).ℓ k z)

variable {p Λ A G} [hG : IsFiniteZpModule p G] [IsFiniteZpModule p H] [IsFiniteZpModule p K]
include hG in
theorem mem_ker {J : Ideal A} {x : Iwasawa A G} : x ∈ J.map (algebraMap A _) ↔ mapCoeff G (Ideal.Quotient.mk J) x = 0 := by
  rw [← RingHom.mem_ker, ker_mapCoeff _ (IsNoetherian.noetherian _), J.mk_ker]
include hG in
theorem memI {J : Ideal A} {x : Iwasawa A G} : x ∈ J.map (algebraMap A _) ↔ ∀ U q, (proj U x).coeff q ∈ J :=
  mem_ker.trans ⟨fun h U q => by rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_proj_mapCoeff, h]; rfl,
    fun h => ext_coeff fun U q => (coeff_proj_mapCoeff ..).trans (Ideal.Quotient.eq_zero_iff_mem.2 (h U q))⟩
include hG in
theorem prim_iff {x : Iwasawa A G} : IsPrimitive x ↔ x ∉ ((maximalIdeal A).map (algebraMap A _)).radical :=
  (exists_congr fun n => by rw [mem_ker, map_pow]; rfl).not

theorem hull_finite [Finite G] : HasHull p G := by
  refine ⟨Σ U : OpenSubgroup G, G ⧸ U.toSubgroup, fun A _ _ _ => ⟨Iwasawa A G, algebraMap A _, .id _, .id _, fun k => .mk' (fun x => (proj k.1 x).coeff k.2) fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl, fun x h => ?_, fun J z => memI.trans ⟨fun h _ => h _ _, fun h U q => h ⟨U, q⟩⟩, fun _ _ => id⟩,
    fun f _ => ⟨mapCoeff G f, isLocalHom_mapCoeff f, fun _ => rfl, fun _ => rfl, fun k z => coeff_proj_mapCoeff f z k.1 k.2⟩⟩
  rw [RingHom.id_apply, Iwasawa.isUnit_iff, ← residue_ne_zero_iff_isUnit, ← aug_mapCoeff]
  have := charP_residueField A (Fact.out : p.Prime)
  refine fun z => h (isNilpotent_of_push (1 : G →ₜ* G) (fun g _ => isOfFinOrder_of_finite g) (RingHom.mem_ker.1 ?_))
  rw [ker_push]
  exact Ideal.span_mono (Set.image_mono fun _ _ => rfl) (ker_aug.le z)

local notation "Z" => Multiplicative (Unit → ℤ_[p])
theorem hull_line : HasHull p Z := by
  obtain ⟨E, ec, em⟩ : ∃ E : ∀ (A : Type) [CommRing A] [PComplete p A], Iwasawa A Z ≃+* PowerSeries A, (∀ (A : Type) [CommRing A] [PComplete p A] (a : A), E A (algebraMap A _ a) = .C a) ∧
      ∀ {A A' : Type} [CommRing A] [PComplete p A] [CommRing A'] [PComplete p A'] (f : A →+* A') x, E A' (mapCoeff Z f x) = (E A x).map f :=
    ⟨fun A _ _ => (coords A (.refl Z)).toRingEquiv, fun A _ _ => (coords A (.refl Z)).commutes, coords_mapCoeff _⟩
  refine ⟨ℤ, fun A _ _ _ => ⟨𝕆 A, algebraMap A _, (𝕆.of A).comp (E A).toRingHom,
    (E A).symm.toAddMonoidHom.comp (.mk' (fun x => .mk fun n => x.coeff n) fun x y => by ext n; simp [(lin (R := A) n).1]), laurentCoeffAddHom₂, by simp [ec, ofC],
    fun x => (E A).injective (by ext; simp [coeffOf]), fun x h => unitOf.2 fun z => h ⟨1, by have := charP_residueField A (Fact.out : p.Prime); simpa [← em] using z⟩, fun _ _ => memMap, fun J z m => ?_⟩, ?_⟩
  · obtain rfl | ne := eq_or_ne J ⊤
    · simp [Ideal.map_top]
    have := Ideal.Quotient.nontrivial_iff.2 ne
    have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := J))
    have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := J))
    have : PComplete p (A ⧸ J) := .of_mem (maximalIdeal _) (map_nonunit (Ideal.Quotient.mk J) _ (PComplete.mem_maximalIdeal p A))
    exact mem_ker.2 ((E _).injective (by ext; simp [em, Ideal.Quotient.eq_zero_iff_mem, coeff_mem m]))
  · intro A A' _ _ _ _ _ _ f _
    dsimp only
    exact ⟨𝕆.map f, localMap f, by simp [mapOf, em], fun z => (E _).injective (by ext; simp [em, coeffMap]), coeffMap f⟩

@[reducible] def Hull.prod (X : Hull p Λ A G) (Y : Hull p Λ' X.B H) [PComplete p A] (E : Iwasawa A K ≃ₐ[A] Iwasawa (Iwasawa A G) H) : Hull p (Λ' × Λ) A K :=
  haveI back (J : Ideal A) : (J.map (algebraMap A (Iwasawa A G))).map (algebraMap _ _) ≤ (J.map (algebraMap A (Iwasawa A K))).comap E.symm := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_le_iff_le_comap]; exact fun a m => by simpa using Ideal.mem_map_of_mem (algebraMap A (Iwasawa A K)) m
  { B := Y.B, c := Y.c.comp X.c, ι := Y.ι.comp ((mapCoeff H X.ι).comp E.toAlgHom.toRingHom), r := .mk' (fun z => E.symm (mapAdd H X.r (Y.r z))) (by simp), ℓ k := (X.ℓ k.2).comp (Y.ℓ k.1)
    ι_alg a := by simp [Iwasawa.algebraMap_apply (A := Iwasawa A G) a, Hull.ι_alg]
    r_ι x := E.injective (ext_coeff (by simp [Hull.r_ι]))
    unit x h := Y.unit (mapCoeff H X.ι (E x)) <| prim_iff.2 fun ⟨n, m⟩ => prim_iff.1 h <| by
      rw [← map_pow, memI] at m
      obtain ⟨k, e⟩ := Ideal.map_radical_le _ ((memI (x := E x ^ n) (J := ((maximalIdeal A).map (algebraMap A _)).radical)).2 fun U q =>
        by_contra fun c => m U q (by rw [coeff_proj_mapCoeff]; exact X.unit _ (prim_iff.2 c)))
      exact ⟨n * k, by simpa [pow_mul] using back _ e⟩
    mem J z := by simp [← Ideal.map_map, Hull.mem]
    r_mem J z m := back J (memI.2 fun U q => by rw [coeff_proj_mapAdd]; exact X.r_mem J _ (memI.1 (Y.r_mem _ z (by rwa [Ideal.map_map])) U q)) }

theorem HasHull.prod (a : HasHull p G) (b : HasHull p H) (e : K ≃* G × H) : HasHull p K := by
  obtain ⟨Λ, X, a⟩ := a
  obtain ⟨Λ', Y, b⟩ := b
  obtain ⟨E, em⟩ : ∃ E : ∀ (A : Type) [CommRing A] [PComplete p A], Iwasawa A K ≃ₐ[A] Iwasawa (Iwasawa A G) H,
      ∀ {A A' : Type} [CommRing A] [PComplete p A] [CommRing A'] [PComplete p A'] (f : A →+* A') x, E A' (mapCoeff K f x) = mapCoeff H (mapCoeff G f) (E A x) :=
    ⟨fun A _ _ => (pushEquiv A ⟨e, IsFiniteZpModule.continuous e.toMonoidHom, IsFiniteZpModule.continuous e.symm.toMonoidHom⟩).trans (prodEquiv A G H), by simp [push_mapCoeff, prodEquiv_mapCoeff]⟩
  refine ⟨_, fun A _ _ _ => (X A).prod (Y _) (E A), ?_⟩
  intro A A' _ _ _ _ _ _ f l
  obtain ⟨g, l, a1, a2, a3⟩ := a f l
  obtain ⟨h, l, b1, b2, b3⟩ := b g l
  refine ⟨h, l, fun x => (b1 _).trans (congrArg (Y _).ι (ext_coeff (by simp [em, a1]))), fun z => (E A').injective ?_, fun k z => (congrArg ((X A').ℓ k.2) (b3 k.1 z)).trans (a3 ..)⟩
  rw [em]
  exact ext_coeff (by simp [b2, a2])

variable (G) in
theorem hasHull : HasHull p G := by
  obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (G := G)
  refine HasHull.prod hull_finite ?_ e.toMulEquiv
  clear e
  induction n with
  | zero => exact hull_finite
  | succ n ih => exact ih.prod hull_line ⟨⟨fun x => (.ofAdd (Fin.tail x.toAdd), .ofAdd fun _ => x.toAdd 0), fun x => .ofAdd (Fin.cons (x.2.toAdd ()) x.1.toAdd), fun _ => by simp, fun _ => rfl⟩, fun _ _ => rfl⟩

variable [PComplete p A] (X : Hull p Λ (𝕆 A) G)
def Hull.neg : X.B →+ X.B := .mk' (fun z => z - X.ι (inc A G (pos (X.r z)))) fun _ _ => by simp only [map_add]; ring
theorem Hull.map_eq (J : Ideal A) : J.map (X.ι.comp (algebraMap A _)) = (J.map (algebraMap A _)).map X.c := by
  rw [Ideal.map_map]; exact congrArg (Ideal.map · J) (RingHom.ext fun a => (congrArg X.ι (Iwasawa.algebraMap_apply a)).trans (X.ι_alg _))
theorem Hull.pure {J : Ideal A} {z} (m : z ∈ J.map (X.ι.comp (algebraMap A _))) : X.r z ∈ J.map (algebraMap A _) := by
  rw [IsScalarTower.algebraMap_eq A (𝕆 A), ← Ideal.map_map]; exact X.r_mem _ _ (X.map_eq J ▸ m)
theorem Hull.cut (J : Ideal A) (z) : (∀ k : Λ × ℤ, (X.ℓ k.1 (X.neg z)).coeff k.2 ∈ J) ↔ ∃ u, z - X.ι (inc A G u) ∈ J.map (X.ι.comp (algebraMap A _)) := by
  simp only [Prod.forall, ← memMap, ← X.mem, ← X.map_eq]
  refine ⟨fun h => ⟨_, h⟩, fun ⟨u, m⟩ => ?_⟩
  rw [show X.neg z = X.neg (z - X.ι (inc A G u)) by simp [neg, X.r_ι, pos_inc]]
  refine sub_mem m ((Ideal.map_map ..).le (Ideal.mem_map_of_mem _ (mem_map_iff_forall_measureCoeff_mem.2 fun U q k => ?_)))
  rw [cf_inc_eq_ite, coeff_pos]; split
  exacts [mem_map_iff_forall_measureCoeff_mem.1 (X.pure m) .., zero_mem _]

end ArtinAllFields.EF.MC.BoundaryRing₂
