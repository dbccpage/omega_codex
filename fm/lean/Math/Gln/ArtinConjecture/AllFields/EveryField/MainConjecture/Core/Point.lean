import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Stage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Induction
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.Tuples
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.Members
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.EF.MC.CoreGluing
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {K : Fld E} [B.Over K.G] {n : ℕ} {ι A O R R' R'' G : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [CommRing R'] [IsCNL R'] [CommRing R''] [IsCNL R''] [CommRing A] [IsCNL A] [Algebra ℤ_[p] A]
  [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] [CommGroup G] [TopologicalSpace G] (f : R →+* R') [IsLocalHom f]
  {j : Blk.Unr p →+* R} {x : MatRep K.G ι R} {X Q S T : K.Lev} {t : Bool} {P : Rep p n A}

open MemberSystems (measureRingMap_measureRingMap amap_down_comm amap_euler_eq_euler_map)
theorem coeff_measureRingMap (θ : 𝔸 R G) (U g k) : co (measureRingMap f θ) U g k = f (co θ U g k) := by rw [co, measureRingMap, coeff_proj_mapCoeff, 𝕆.coeff_map, co]
theorem rep_map [Algebra ℤ_[p] R] {P : Rep p n R} {N} (h : IsRep E K.G N P) : (P.map f).rep K = (P.rep K).map f :=
  let _ := (f.comp (algebraMap ℤ_[p] R)).toAlgebra
  MonoidHom.ext fun g => by rw [(h.map f).rep_apply, MatRep.map_apply, h.rep_apply, map_toMat]; rfl
omit [IsLocalHom f] in
theorem map_map (g : R' →+* R'') (x : MatRep K.G ι R) : (x.map f).map g = x.map (g.comp f) := rfl
include f in
theorem complete [PComplete p R] : PComplete p R' := .of_mem (maximalIdeal _) <| by simpa using map_nonunit f _ (PComplete.mem_maximalIdeal p R)

variable [PComplete p R'] (𝔤 : Ground B K)
theorem small [Algebra ℤ_[p] R] {P : Rep p n R} (h : IsRep E K.G Q.set P) (l : 𝔤.X ⊔ Q ≤ S) : Small S ((P.map f).rep K) :=
  let _ := (f.comp (algebraMap ℤ_[p] R)).toAlgebra
  ((h.map f).mono (k := K.K) (L := K.K) le_rfl (le_sup_right.trans l : Q ≤ S)).small
    (𝔤.tame.mono (Set.diff_subset_diff_left (le_sup_left.trans l : 𝔤.X ≤ S)))

variable [PComplete p R]
theorem star_Xi (h : Small S x) (l : X ≤ S) {N} {U : OpenSubgroup S.LevelClassGroup} (hU : IsKer X.set N U) {J : Ideal R'} {θ} :
    Star J U θ (measureRingMap f (Xi B t j x S)) ↔ Star J U θ (Xi B t (f.comp j) (x.map f) S) := by
  obtain ⟨b, hb, H⟩ := Xi_map B t j h l f
  obtain ⟨u, hu, e⟩ := H S le_rfl
  have s : Sim (localIn S.toCl X.set) _ _ := ⟨u, _, hu, hb.map (glob X S), supp_glob l b, e⟩
  have le : localIn S.toCl X.set ≤ U := iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 fun g hg =>
    (QuotientGroup.eq_one_iff (S.toCl g)).1 (hU.tame.triv w hw g hg)
  have q := sim_equivalence (R := R') (localIn S.toCl X.set)
  exact ⟨fun k => k.congr le (q.refl _) (q.symm s), fun k => k.congr le (q.refl _) s⟩

variable [IsFiniteZpModule p G]
include p in
theorem isPrimitive_amap_iff {θ : 𝔸 R G} : IsPrimitive (measureRingMap f θ) ↔ IsPrimitive θ := isPrimitive_mapCoeff _
theorem primitive_Xi (h : Small S x) : IsPrimitive (Xi B t (f.comp j) (x.map f) S) ↔ IsPrimitive (Xi B t j x S) := by
  obtain ⟨b, hb, H⟩ := Xi_map B t j h le_rfl f
  obtain ⟨u, hu, e⟩ := H S le_rfl
  rw [← isPrimitive_amap_iff f, e, isPrimitive_mul, and_iff_right (IsPrimitive.of_isUnit ((hu.map _).mul (hb.map _)))]
theorem ext_co {a b : 𝔸 R G} (h : ∀ U g k, co a U g k = co b U g k) : a = b :=
  ext_coeff fun U => QuotientGroup.mk_surjective.forall.2 fun g => 𝕆.ext (h U g)
theorem star_mono {I J : Ideal R} {U} {θ Ξ : 𝔸 R G} (h : Star I U θ Ξ) (l : I ≤ J) : Star J U θ Ξ := h.imp fun _ k => Ideal.map_mono l k

theorem star_retract (s : R' →+ R) (one : s 1 = 1) (lin : ∀ a x, s (f a * x) = a * s x) {J : Ideal R} {U} {θ Ξ : 𝔸 R G}
    (h : Star (J.map f) U (measureRingMap f θ) (measureRingMap f Ξ)) : Star J U θ Ξ := by
  rcases eq_or_ne J ⊤ with rfl | ne
  · exact ⟨0, by rw [Ideal.map_top]; trivial⟩
  obtain ⟨W, _, _, q, onto, ker, r, hr⟩ : ∃ (W : Type) (_ : CommRing W) (_ : Nontrivial W) (q : R' →+* W), Function.Surjective q ∧ (J.map f).map q = ⊥ ∧
      ∃ r : W →+ R ⧸ J, ∀ x, r (q x) = s x := by
    have k (x) (hx : x ∈ J.map f) : ∀ y, s (x * y) ∈ J := by
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ a b y => ?_) (fun c x _ a y => ?_) hx
      · rintro _ ⟨a, ha, rfl⟩ y; rw [lin]; exact J.mul_mem_right _ ha
      · rw [add_mul, map_add]; exact add_mem (a y) (b y)
      · rw [smul_eq_mul, mul_comm c, mul_assoc]; exact a _
    exact ⟨R' ⧸ J.map f, _, Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal R').ne_top
      (Ideal.map_le_iff_le_comap.2 fun a ha => map_nonunit f a (le_maximalIdeal ne ha))), Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective,
      Ideal.map_quotient_self _, QuotientAddGroup.lift (J.map f).toAddSubgroup ((Ideal.Quotient.mk J).toAddMonoidHom.comp s)
        fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using k x hx 1), fun _ => rfl⟩
  have := isCNL_of_surjective_of_nontrivial q onto
  have : IsLocalHom q := .of_surjective q onto
  have : PComplete p W := complete q
  have k := h.map q
  rw [ker, measureRingMap_measureRingMap, measureRingMap_measureRingMap] at k
  let _ := (q.comp f).toAlgebra
  have : IsLocalHom (algebraMap R W) := inferInstanceAs (IsLocalHom (q.comp f))
  refine Star.descend (R' := W) ⟨r, fun a => onto.forall.2 fun x => ?_⟩ (by simpa [one] using hr 1) k
  change r (q (f a) * q x) = a • r (q x)
  rw [← map_mul, hr, hr, lin]; rfl

theorem star_members (fin : 𝔤.FinalFields n) (h : IsTuple Q P) {I J : Type} [Finite J] {𝔞 : J → Ideal A} (ne : ∀ k, 𝔞 k ≠ ⊤) {e : ℕ}
    (op : ∀ k, maximalIdeal A ^ e ≤ 𝔞 k) (thin : ∀ k, Thin P (𝔞 k) K) (φ : A →+* R) [IsLocalHom φ] {mem : I → R →+* O} [∀ a, IsLocalHom (mem a)]
    (hm : Members j mem) {a θ} (hθ : 𝔤.IsEigen (𝔤.X ⊔ Q) (((P.map φ).rep K).map (mem a)) θ) (m : Mod (𝔤.X ⊔ Q) S) {U : OpenSubgroup S.LevelClassGroup}
    (hU : IsKer 𝔤.X.set Q.set U) : Star ((⨅ k, (𝔞 k).map φ).map (mem a)) U (θ S) (Xi B 𝔤.t Ints.unr (((P.map φ).rep K).map (mem a)) S) := by
  refine 𝔤.stage j hm (small φ 𝔤 h.toIsRep le_rfl) le_sup_left m ⟨hU.cyclic, hU.tame.triv, fun _ => False.elim⟩
    (fun k => ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.map_le_iff_le_comap.2 fun a ha => map_nonunit φ a (le_maximalIdeal (ne k) ha)))
    (fun k => ?_) hθ
  obtain ⟨c, v, H⟩ := ((h.eventually_virt_mem_induced (op k) (ne k) (thin k) m.fixed hU).and (fin A _ e (op k) (ne k))).exists
  have mono {Φ Ψ : ∀ F, IsInGaloisPExtension K F → Prop} (h : ∀ F l, Φ F l → Ψ F l) : induced K 𝔤.X.set Φ ≤ induced K 𝔤.X.set Ψ :=
    AddSubgroup.closure_mono fun _ ⟨F, l, a, b⟩ => ⟨F, l, h F l a, b⟩
  refine mono (fun F l r => ?_) v
  obtain ⟨_, cl, -⟩ := r.1
  exact H P F l ⟨_, h.toIsRep⟩ (h.clean l.le cl) r.1 r.2 R O I j φ mem hm

theorem iInf_map_le {J : Type} [Finite J] {φ : A →+* R} (inf : ∀ 𝔞 𝔟 : Ideal A, 𝔞.map φ ⊓ 𝔟.map φ ≤ (𝔞 ⊓ 𝔟).map φ) (𝔞 : J → Ideal A) :
    ⨅ k, (𝔞 k).map φ ≤ (⨅ k, 𝔞 k).map φ := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => simp [Ideal.map_top]
  | cons k s _ ih => rw [Finset.inf_cons, Finset.inf_cons]; exact (inf_le_inf_left _ ih).trans (inf _ _)

theorem star_tuple (fin : 𝔤.FinalFields n) (h : IsTuple Q P) [IsReduced A] (res : ∀ r : A, ∃ a : ℤ, r - a ∈ maximalIdeal A) {J : Type} [Finite J]
    {𝔞 : J → Ideal A} (ne : ∀ k, 𝔞 k ≠ ⊤) {e : ℕ} (op : ∀ k, maximalIdeal A ^ e ≤ 𝔞 k) (thin : ∀ k, Thin P (𝔞 k) K) (z : A →+* O) [IsLocalHom z]
    {θ} (hθ : 𝔤.IsEigen (𝔤.X ⊔ Q) ((P.map z).rep K) θ) (m : Mod (𝔤.X ⊔ Q) S) {U : OpenSubgroup S.LevelClassGroup} (hU : IsKer 𝔤.X.set Q.set U) :
    Star ((⨅ k, 𝔞 k).map z) U (θ S) (Xi B 𝔤.t Ints.unr ((P.map z).rep K) S) := by
  have := h.finite
  obtain ⟨O₁, R, I, _, _, _, _, _, _, _, i, j, φ, mem, _, _, _, he, hm, inf, a, ha⟩ := exists_members h.flat res z
  obtain ⟨s, one, lin⟩ := exists_retract i he
  have ex : ((P.map φ).rep K).map (mem a) = ((P.map z).rep K).map i := by rw [rep_map φ h.toIsRep, rep_map z h.toIsRep, map_map, map_map, ha]
  have unr : i.comp Ints.unr = Ints.unr (p := p) := RingHom.ext fun a => Ints.inj (p := p) <| by
    rw [Ints.e_unr, ← Ints.e_unr (O := O), ← he]; rfl
  have hθ' := isEigen_map i he (small z 𝔤 h.toIsRep le_rfl) le_sup_left hθ
  rw [← ex] at hθ'
  refine star_retract i s one lin ?_
  rw [star_Xi i (small z 𝔤 h.toIsRep m.le) (le_sup_left.trans m.le) hU, unr, ← ex, Ideal.map_map, ← ha, ← Ideal.map_map]
  have := star_members 𝔤 fin h ne op thin φ hm hθ' m hU
  exact star_mono this (Ideal.map_mono (iInf_map_le inf 𝔞))

section
variable (fam : IsFamily Q P) (z : Cls Q P) (i : z.O →+* O) [IsLocalHom i]
include fam
theorem star_stage (fin : 𝔤.FinalFields n) (e : ℕ) : ∀ᶠ m in NatHyperfilter, ∀ θ, 𝔤.IsEigen (𝔤.X ⊔ z.Q' m) (((z.Z m).map i).rep K) θ → ∀ S, Mod (𝔤.X ⊔ z.Q' m) S →
    ∀ U, IsKer 𝔤.X.set (z.Q' m).set U → Star (maximalIdeal O ^ e) U (θ S) (Xi B 𝔤.t Ints.unr (((z.Z m).map i).rep K) S) := by
  obtain ⟨R, J, _, _, _, _, π, 𝔞, _, _, res, ne, ⟨f, op⟩, le, H⟩ := exists_tuples fam z e
  filter_upwards [H] with m ⟨T, h, thin, ht, hx⟩
  have : ((z.Z m).map i).rep K = (T.map (i.comp π)).rep K := congrArg asHom <| funext fun g => by
    dsimp only [Rep.map]; rw [← ht, ← hx _ g.2]; rfl
  rw [this]
  exact fun θ hθ S m U hU => star_mono (star_tuple 𝔤 fin h res ne op thin _ hθ m hU)
    (Ideal.map_le_iff_le_comap.2 fun r hr => map_mem_pow i (le r (Ideal.mem_iInf.1 hr)))

theorem repLim : RepLim (fun m => ((z.Z m).map i).rep K) ((P.map (i.comp (z.z : A →+* z.O))).rep K) := by
  intro s k l e
  have mem := DeterminantLimit.ofSeq_mem z.ap.tuple.exists.choose_spec.field (s := s)
  by_cases hs : ofSeq p s ∈ K.G
  · filter_upwards [mem.1 hs, z.ap.tuple, z.ap.x s hs e] with m hm h H
    rw [rep_map i h.toIsRep, rep_map _ fam.toIsRep, ← map_map, ← rep_map _ fam.toIsRep]
    simp only [MatRep.extZero, dif_pos hs, dif_pos hm, MatRep.map_apply, Matrix.map_apply, ← map_sub]
    rw [h.rep_apply, (fam.toIsRep.map (z.z : A →+* z.O)).rep_apply, toMat_apply, toMat_apply, z.ap.t]
    exact map_mem_pow i (Ideal.mul_sub_mul_mem _ (by simp) (H k l))
  · filter_upwards [Ultrafilter.eventually_not.2 (mem.not.1 hs)] with m hm
    simp only [MatRep.extZero, dif_neg hs, dif_neg hm, sub_self, zero_mem]

theorem exists_point (fin : 𝔤.FinalFields n) {φ : A →+* R} [IsLocalHom φ] {θ : Sys K R} (int : 𝔤.Interpolates j Q P φ θ) {r : R} (hr : r ≠ 0)
    (l : 𝔤.X ⊔ Q ≤ S) : ∃ (O : Type) (_ : CommRing O) (_ : IsCNL O) (y : R →+* O) (_ : IsLocalHom y), y r ≠ 0 ∧
      (∀ T (h : S ≤ T), measureRingMap y (down h (θ T)) = measureRingMap y (euler ((P.map φ).rep K) S T * θ S)) ∧
      (IsPrimitive (θ S) → IsPrimitive (Xi B 𝔤.t j ((P.map φ).rep K) S) → ∀ U, IsKer 𝔤.X.set Q.set U →
        Star ⊥ U (measureRingMap y (θ S)) (measureRingMap y (Xi B 𝔤.t j ((P.map φ).rep K) S))) := by
  obtain ⟨O₀, O, O', _, _, _, _, _, _, _, _, _, _, _, z, i, u, y, _, _, _, _, ne, hφ, hj, Q', Z, Θ, ap, ⟨θ', eig, lim⟩, hΘ⟩ := int r hr
  have : PComplete p O' := complete y
  have rl := repLim fam ⟨O₀, z, Q', _, ap⟩ i
  have ss := star_stage 𝔤 fam ⟨O₀, z, Q', _, ap⟩ i fin
  dsimp only at rl ss
  obtain ⟨S', st, hS⟩ := lim S l
  have lX := le_sup_left.trans l
  have mod : ∀ᶠ m in NatHyperfilter, Mod (𝔤.X ⊔ Q' m) (S' m) := by
    filter_upwards [(stages_const 𝔤.field 𝔤.fixed).mod 𝔤.field st lX, ap.stages.mod 𝔤.field st (le_sup_right.trans l)] with m a b
    exact ⟨sup_le a.le b.le, a.fixed⟩
  have hx := small (i.comp (z : A →+* O₀)) 𝔤 fam.toIsRep l
  have hR := small φ 𝔤 fam.toIsRep l
  have hx' := (ap.tuple.and mod).mono fun m h => small i 𝔤 h.1.toIsRep h.2.le
  have ex : ((P.map φ).rep K).map y = ((P.map (i.comp (z : A →+* O₀))).rep K).map (u.comp (algebraMap O _)) := by
    rw [rep_map _ fam.toIsRep, rep_map _ fam.toIsRep, map_map, map_map]; exact congrArg _ (RingHom.ext hφ)
  have ej : y.comp j = (u.comp (algebraMap O _)).comp Ints.unr := RingHom.ext hj
  refine ⟨O', _, ‹_›, y, ‹_›, ne, fun T h => ?_, fun pθ pΞ U hU => ?_⟩
  · obtain ⟨T', st', hT⟩ := lim T (l.trans h)
    rw [map_mul, amap_down_comm, ← hΘ T (l.trans h), ← amap_down_comm, IsLim.down_eq 𝔤.field st hx hx' rl hS st' h hT, map_mul, hΘ S l, amap_euler_eq_euler_map, amap_euler_eq_euler_map, ex,
      MatRep.base, map_map]
    filter_upwards [eig, mod, st.mod 𝔤.field st' h] with m e a b k
    exact e.norms _ _ k a ⟨a.le.trans k, b.fixed⟩
  rw [star_Xi y hR lX hU, ex, ej, ← star_Xi _ hx lX hU, ← measureRingMap_measureRingMap, ← hΘ S l, ← Ideal.map_bot (f := u)]
  refine Star.map u (IsLim.star B 𝔤.t _ 𝔤.field st hx hx' rl hS 𝔤.fixed ap.stages ?_ ?_ (fun e => ?_) hU)
  · rwa [← isPrimitive_amap_iff u, hΘ S l, isPrimitive_amap_iff]
  · rwa [← primitive_Xi (u.comp (algebraMap O _)) hx, ← ex, ← ej, primitive_Xi y hR]
  · filter_upwards [eig, mod, ss e] with m a b H
    exact H _ a _ b
end

theorem mem_tameKer {X Q} {g} : g ∈ tameKer X Q S ↔ ∀ γ : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p], Tame X Q γ → γ g = 1 := by
  simp only [tameKer, Subgroup.mem_iInf]; rfl

variable (fam : IsFamily Q P) (fin : 𝔤.FinalFields n) {φ : A →+* R} [IsLocalHom φ] {θ : Sys K R} (int : 𝔤.Interpolates j Q P φ θ)
include fam fin int
theorem norms (l : 𝔤.X ⊔ Q ≤ S) (h : S ≤ T) : down h (θ T) = euler ((P.map φ).rep K) S T * θ S := by
  refine ext_co fun U g k => sub_eq_zero.1 (by_contra fun ne => ?_)
  obtain ⟨O, _, _, y, _, ne, H, -⟩ := exists_point 𝔤 fam fin int ne l
  exact ne (by rw [map_sub, ← coeff_measureRingMap, ← coeff_measureRingMap, H, sub_self])

theorem main [IsDomain R] [CharZero R]
    (res : ∀ S ≥ 𝔤.X ⊔ Q, Associated (mapCoeff _ (residue _) (θ S)) (mapCoeff _ (residue _) (Xi B 𝔤.t j ((P.map φ).rep K) S))) (l : 𝔤.X ⊔ Q ≤ S) :
    Sim (tameKer 𝔤.X.set Q.set S) (θ S) (Xi B 𝔤.t j ((P.map φ).rep K) S) := by
  obtain ⟨T, vis, γ, tame, pΞ⟩ := exists_primitive B 𝔤.t j (small φ 𝔤 fam.toIsRep l) l 𝔤.fixed
  induction vis using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have pθ : IsPrimitive (push _ γ (θ T)) := fun nil => pΞ <| by
      obtain ⟨u, e⟩ := res T l
      rw [← push_mapCoeff, ← e, map_mul, push_mapCoeff]; exact (Commute.all _ _).isNilpotent_mul_right nil
    refine sim_of_star ?_ (fun g h => mem_tameKer.2 fun γ t => ?_) γ (fun g h => mem_tameKer.1 h γ tame) pθ pΞ fun U le cy =>
      star_of_points (pθ.of_push γ) (pΞ.of_push γ) fun r hr => ?_
    · simp only [tameKer, Subgroup.coe_iInf]
      exact isClosed_iInter fun γ => isClosed_iInter fun _ => isClosed_eq γ.continuous continuous_const
    · simpa [(Fact.out : p.Prime).ne_zero] using congrArg Multiplicative.toAdd (mem_tameKer.1 h γ t)
    obtain ⟨O, _, _, y, _, ne, -, H⟩ := exists_point 𝔤 fam fin int hr l
    exact ⟨O, _, ‹_›, y, ‹_›, ne, H (pθ.of_push γ) (pΞ.of_push γ) U ⟨cy,
      fun w hw g hg => (QuotientGroup.eq_one_iff _).2 (le (mem_tameKer.2 fun γ t => t.triv w hw g hg)),
      fun w hw g hg => (QuotientGroup.eq_one_iff _).2 (le (mem_tameKer.2 fun γ t => t.unr w hw g hg))⟩⟩
  | @head S S' h _ ih =>
    have hx := small φ 𝔤 fam.toIsRep l
    obtain ⟨u, hu, e⟩ := Xi_down B 𝔤.t j hx h.1.le
    let c : S'.LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map le_rfl h.1.le
    have hc (g : K.G) : c (S'.toCl g) = S.toCl g := by simpa only [cl_coe] using Cl.map_cl (S := S.set) (T := S'.set) le_rfl h.1.le g.2
    obtain ⟨v, b, hv, hb, s, e⟩ := (ih (l.trans h.1.le)).cancel (N := tameKer 𝔤.X.set Q.set S) (φ := c)
      (fun g hg => mem_tameKer.2 fun γ t => mem_tameKer.1 hg (γ.comp c)
        ⟨fun w hw g hg => (congrArg γ (hc g)).trans (t.triv w hw g hg), fun w hw g hg => (congrArg γ (hc g)).trans (t.unr w hw g hg)⟩)
      (primitive_euler hx fun v hv _ => (h.2 v hv).1) (norms 𝔤 fam fin int l h.1.le) e
    exact ⟨v * u, b, hv.mul hu, hb, s, by rw [e, map_mul]; ring⟩

end ArtinAllFields.EF.MC.CoreGluing
