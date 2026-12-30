import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PartBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMaps
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex
open CategoryTheory IsLocalRing Function
open ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.CyclicPatchedModules.Compression₂
open ArtinAllFields.OperatorCalculus (tens)
variable {B B' K : Type} {Ω : Type*} [CommRing B] [CommRing B'] [Field K] {X Y Z : OrdinaryComplexParts B Ω} {e : Ω →₀ B} {𝔐 𝔐' : Set Ω} {c c' : ℕ} {i j : ℤ}
  {γ : CyclicPatchedModules.Mat X.X Y.X} {γ' : CyclicPatchedModules.Mat Y.X Z.X} {I I' I'' : Ideal B}

def KosRel {P P' : CyclicPatchedModules.Cx B} (a : Fin (c + 1) → B) (M : Finset (Fin (c + 1)) → CyclicPatchedModules.Mat P P') : Prop :=
  ∀ (J : Finset _) (r s : ℤ), r + J.card + 1 = s → CyclicPatchedModules.comm J.card (M J) r s = ∑ l ∈ Jᶜ, ((-1) ^ (J.filter (· < l)).card * a l) • M (insert l J) r s

theorem comm_apply {P P' : CyclicPatchedModules.Cx B} (M : CyclicPatchedModules.Mat P P') (n r s x) :
    CyclicPatchedModules.comm n M r s x = M (r + 1) s (dif P r _ x) - (n.negOnePow : ℤ) • dif P' (r + n) s (M r _ x) := rfl

theorem KosRel.bc {P P' : CyclicPatchedModules.Cx B} {a : Fin (c + 1) → B} {M : _ → CyclicPatchedModules.Mat P P'} (h : KosRel a M) (f : B →+* B') : KosRel (f ∘ a) fun J => coefficientGradedMap (tens f) (M J) :=
  fun J r s e => OrdinaryComplexParts.up_ext fun x => by
    simpa only [comm_apply, cmat_apply₂, OrdinaryComplexParts.cent_tens_apply_up, OrdinaryComplexParts.dif_up, map_sub, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smulₛₗ,
      map_mul, map_pow, map_neg, map_one, Function.comp_apply] using congrArg (fun g => OrdinaryComplexParts.up f P' s (g x)) (h J r s e)

namespace OrdinaryComplexParts
theorem IsTr.mono (h : IsTr X Y 𝔐' c γ) (l : 𝔐 ⊆ 𝔐') : IsTr X Y 𝔐 c γ := ⟨h.ch, fun T m => h.inter T (l m)⟩

theorem IsTr.comp (h' : IsTr Y Z 𝔐 c' γ') (h : IsTr X Y 𝔐 c γ) : IsTr X Z 𝔐 (c + c') (γ' ∘[c] γ) :=
  ⟨h'.ch.comp h.ch, fun T m => (h'.inter T m).comp (h.inter T m) h'.ch h.ch⟩

theorem Sees.mono {θ θ'} (h : Sees X Y 𝔐' θ j c γ) (l : 𝔐 ⊆ 𝔐') (e : ∀ T ∈ 𝔐, θ T = θ' T) : Sees X Y 𝔐 θ' j c γ :=
  let ⟨i, a, y, b, ε, d, k⟩ := h.ex
  ⟨h.1.mono l, i, a, y, b, ε, d, fun T m => (k T (l m)).trans (e T m)⟩

theorem IsTr.act (h : IsTr X Y 𝔐 c γ) (s : ∀ T ∈ e.support, T ∈ 𝔐) : CyclicPatchedModules.Inter ⊥ c γ (X.act e) (Y.act e) := inter_iff.2 fun i j l => by
  refine mem_eq (Submodule.sum_mem _ fun T m => Submodule.smul_mem _ (e T) ((h.inter T (s T m)).entry i j)) (LinearMap.ext fun x => ?_)
  simp [act_apply, smul_sub]
end OrdinaryComplexParts

variable [IsLocalRing B]

theorem Indep.map [IsLocalRing B'] {f : B →+* B'} {x : Fin c → B} (h : Indep I x) (su : Surjective f) (l : RingHom.ker f ≤ I) : Indep (I.map f) (f ∘ x) := by
  have m := map_maximalIdeal_of_surjective f su
  refine ⟨fun i => m ▸ Ideal.mem_map_of_mem _ (h.mem i), fun a k i => ?_⟩
  obtain ⟨a, rfl⟩ := su.comp_left a
  simp only [Function.comp_apply, ← map_mul, ← map_sum] at k
  rw [← m, ← Ideal.map_pow, ← Ideal.map_sup, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ su, sup_of_le_left (le_sup_of_le_left l)] at k
  exact m ▸ Ideal.mem_map_of_mem _ (h.indep a k i)

theorem Apart.map [IsLocalRing B'] {f : B →+* B'} (h : Apart I I' c) (su : Surjective f) (l : RingHom.ker f ≤ I') : Apart (I.map f) (I'.map f) c :=
  let ⟨_, m, k⟩ := h
  ⟨_, fun i => Ideal.mem_map_of_mem _ (m i), k.map su l⟩

theorem Good.congr {P P' : CyclicPatchedModules.Cx B} {g g' : CyclicPatchedModules.Mat P P'} (h : Good j c g) (k : ∀ i, i + c = j → g i j - g' i j ∈ nulls P P' ⊥ i j) : Good j c g' :=
  let ⟨i, e, y, a, b⟩ := h
  ⟨i, e, y, a, fun m => b (by simpa using add_mem (map_cyc (mem_nulls_of_le (k i e) bot_le) a) m)⟩

namespace OrdinaryComplexParts
section
variable (m : X.Part e) (m' : Y.Part e)

def cp (γ : CyclicPatchedModules.Mat X.X Y.X) : CyclicPatchedModules.Mat m.P m'.P := fun i j => (m'.π.f j).hom ∘ₗ γ i j ∘ₗ (m.ι.f i).hom

theorem isCh_cp (h : IsChainMapMod ⊥ c γ) : IsChainMapMod ⊥ c (cp m m' γ) :=
  ((isCh_zero_mat m'.π).comp (k := c) (h.comp (k := c) (isCh_zero_mat m.ι))).congr fun i j l => by rw [mat_comp_at _ _ l, comp_mat_at]; rfl

variable (h : IsTr X Y 𝔐 c γ) (s : ∀ T ∈ e.support, T ∈ 𝔐)
include h s

theorem cp_comp_sub_mem_nulls (l : i + c = j) : (m'.ι.f j).hom ∘ₗ cp m m' γ i j - γ i j ∘ₗ (m.ι.f i).hom ∈ nulls _ _ ⊥ i j ∧
    cp m m' γ i j ∘ₗ (m.π.f i).hom - (m'.π.f j).hom ∘ₗ γ i j ∈ nulls _ _ ⊥ i j := by
  have k := sub_mem (add_mem ((h.act s).entry i j) (h.ch.post_nulls (htpy m.πι ⊥ i) j)) (h.ch.pre_nulls (htpy m'.πι ⊥ j) i)
  constructor
  · ent sub_mem (h.ch.post_nulls (post m.ι (htpy m.ιπ ⊥ i)) j) (pre m.ι k) with [cp]
  · ent add_mem (h.ch.pre_nulls (pre m'.π (htpy m'.ιπ ⊥ j)) i) (post m'.π k) with [cp]

theorem inter_cp_conj_op {T} (t : T ∈ 𝔐) : CyclicPatchedModules.Inter ⊥ c (cp m m' γ) (m.ι ≫ X.op T ≫ m.π) (m'.ι ≫ Y.op T ≫ m'.π) := inter_iff.2 fun i j l => by
  obtain ⟨a, b⟩ := cp_comp_sub_mem_nulls m m' h s l
  ent add_mem (sub_mem (pre m.ι (pre (X.op T) b)) (post m'.π (post (Y.op T) a))) (post m'.π (pre m.ι ((h.inter T t).entry i j)))
end

variable {κ : B →+* K} {ϑ : Ω → K} {val val' val'' : Ω → B}

theorem good_of_sees (m : X.Part e) (m' : Y.Part e) (hκ : RingHom.ker κ = maximalIdeal B) (un : Unital 𝔐 ϑ (emap κ e)) (h : SeesAt X Y 𝔐 κ ϑ j c γ) :
    Good j c (cp m m' γ) := by
  have : IsLocalHom κ := ⟨fun a u => not_not.1 fun n => u.ne_zero (hκ.ge n)⟩
  obtain ⟨i, l, y, cy, ε, co, k⟩ := h.ex
  refine ⟨i, l, ?_⟩
  by_contra! n
  have z : cp (m.bc κ) (m'.bc κ) (coefficientGradedMap (tens κ) γ) i j = 0 := up_ext (P := m.P) fun x =>
    up_small (P := m'.P) hκ.ge (sup_le (m'.min _ _) le_rfl (n x (m.min _ _ ⟨x, rfl⟩)))
  have a := (cp_comp_sub_mem_nulls (m.bc κ) (m'.bc κ) h.1 un.supp l).2
  rw [z] at a
  generalize m.bc κ = m₁, m'.bc κ = m₂ at a
  have b : (((Y.bc κ).act (emap κ e)).f j).hom ∘ₗ coefficientGradedMap (tens κ) γ i j ∈ nulls _ _ ⊥ i j := by
    ent neg_mem (add_mem (post m₂.ι a) (h.ch.pre_nulls (htpy m₂.πι ⊥ j) i))
  refine un.unit.ne_zero (Eq.trans ?_ (co _ (map_cyc b cy)))
  rw [LinearMap.comp_apply, act_apply, map_sum, Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun T t => by rw [map_smul, k T (un.supp T t)]

theorem sees_of_good {m : X.Part e} {m' : Y.Part e} (R : CommonCurve.IsRes m.P j I) (R' : CommonCurve.IsRes m'.P j I') (v : ∀ T, HasVal ⊥ j (m'.ι ≫ Y.op T ≫ m'.π) (val' T))
    (h : IsTr X Y 𝔐 c γ) (s : ∀ T ∈ e.support, T ∈ 𝔐) (g : Good j c (cp m m' γ)) (ap : Apart I I' c) {f : B →+* B'} (l : I ≤ RingHom.ker f) (l' : I' ≤ RingHom.ker f) :
    SeesAt X Y 𝔐 f (f ∘ val') j c γ := by
  have d := sub_add_cancel j c
  obtain ⟨y, cy, ε, co, o⟩ := g.cycle R R' (isCh_cp m m' h.ch) ap d
  obtain ⟨ε', k, z⟩ := exists_form f (ε ∘ₗ (m'.π.f j).hom) fun z b => l' (co _ (hom_apply_mem_boundaries₃ m'.π b))
  refine ⟨h.bc f, _, d, up f X.X _ ((m.ι.f _).hom y), cyc_bot.2 (up_small l (hom_cyc m.ι cy)), ε', z, fun T _ => (k (((Y.op T).f j).hom (γ _ j ((m.ι.f _).hom y)))).trans ?_⟩
  have a : f _ = 0 := GoodMapLemmas.IsCocycleModIdeal.boundary₂ co l' (map_cyc (mem_nulls_of_le (post m'.π (post (Y.op T) (cp_comp_sub_mem_nulls m m' h s d).1)) bot_le) (cyc_mono l cy))
  have b : f _ = 0 := l' (co _ (v T (cp m m' γ _ j y) (cyc_bot.2 ((R'.bd _ (lt_add_one j)).elim _ _))))
  simp [o, sub_eq_zero] at a b
  exact a.symm.trans b

def Hits (X Y : OrdinaryComplexParts B Ω) (𝔐 : Set Ω) (θ : Ω → B) (j : ℤ) (c : ℕ) (γ : CyclicPatchedModules.Mat X.X Y.X) : Prop :=
  ∃ (K : Type) (_ : Field K) (κ : B →+* K), RingHom.ker κ = maximalIdeal B ∧ SeesAt X Y 𝔐 κ (κ ∘ θ) j c γ

structure Pure (X : OrdinaryComplexParts B Ω) (𝔐 : Set Ω) (θ : Ω → B) (e : Ω →₀ B) (j : ℤ) (I : Ideal B) (val : Ω → B) : Prop where
  un : Unital 𝔐 θ e
  res : X.Resolves e j I val
  le : I ≤ RingHom.ker (residue B)
  eq : ∀ T ∈ 𝔐, residue B (val T) = residue B (θ T)

variable {θ : Ω → B}

theorem Hits.good (h : Hits X Y 𝔐 θ j c γ) (un : Unital 𝔐 θ e) (m : X.Part e) (m' : Y.Part e) : Good j c (cp m m' γ) :=
  let ⟨_, _, κ, k, s⟩ := h
  good_of_sees m m' k (un.map κ) s

namespace Pure
variable (h : Pure X 𝔐 θ e j I val) (h' : Pure Y 𝔐 θ e j I' val')
include h

include h' in
theorem hits {m : X.Part e} {m' : Y.Part e} (R : CommonCurve.IsRes m.P j I) (R' : CommonCurve.IsRes m'.P j I') (v : ∀ T, HasVal ⊥ j (m'.ι ≫ Y.op T ≫ m'.π) (val' T))
    (t : IsTr X Y 𝔐 c γ) (ap : Apart I I' c) (g : Good j c (cp m m' γ)) : Hits X Y 𝔐 θ j c γ :=
  ⟨_, inferInstance, residue B, ker_residue, (sees_of_good R R' v t h.un.supp g ap h.le h'.le).mono le_rfl h'.eq⟩

theorem hits_id : Hits X X 𝔐 θ j 0 (mat (𝟙 _)) := by
  obtain ⟨m, R, v⟩ := h.res
  refine h.hits h R R v ⟨isCh_zero_mat _, fun _ _ => inter_mat (by simp)⟩ ⟨0, fun _ => zero_mem _, .nil _⟩
    ((Good.id R (ne_top_of_le_ne_top (RingHom.ker_ne_top _) h.le)).congr fun i l => ?_)
  obtain rfl : i = j := by omega
  ent neg_mem (htpy m.ιπ ⊥ i) with [cp]

include h'

theorem hits_comp (h'' : Pure Z 𝔐 θ e j I'' val'') (t : IsTr X Y 𝔐 c γ) (t' : IsTr Y Z 𝔐 c' γ') (s : Apart I I' c → Hits X Y 𝔐 θ j c γ)
    (s' : Hits Y Z 𝔐 θ j c' γ') (ap : Apart I I'' (c + c')) : Hits X Z 𝔐 θ j (c + c') (γ' ∘[c] γ) := by
  obtain ⟨m, R, -⟩ := h.res
  obtain ⟨m', R', -⟩ := h'.res
  obtain ⟨m'', R'', v⟩ := h''.res
  refine h.hits h'' R R'' v (t'.comp t) ap (((s'.good h.un m' m'').comp R R' R'' (fun a => (s a).good h.un m m')
    (isCh_cp _ _ t.ch) (isCh_cp _ _ t'.ch) ap).congr fun i l => ?_)
  ent post m''.π (t'.ch.post_nulls (cp_comp_sub_mem_nulls m m' t h.un.supp (i := i) rfl).1 j) with [cp, CyclicPatchedModules.comp]

theorem hits_kos {a : Fin (c + 1) → B} {M : _ → CyclicPatchedModules.Mat X.X Y.X} (rel : KosRel a M) (top : M .univ = 0) (z : ∀ l, a l ∈ maximalIdeal B)
    (t : ∀ J, J.card = c → IsTr X Y 𝔐 c (M J)) (s : Hits X Y 𝔐 θ j 0 (M ∅)) (ap : Apart I I' c) : ∃ J, J.card = c ∧ Hits X Y 𝔐 θ j c (M J) := by
  obtain ⟨m, R, -⟩ := h.res
  obtain ⟨m', R', v⟩ := h'.res
  obtain ⟨i, l, y, -, n⟩ := s.good h.un m m'
  obtain rfl : i = j := by omega
  have k : IsKos i a fun J => cp m m' (M J) := by
    refine ⟨z, fun J r s e => LinearMap.ext fun x => ?_, by ext; simp [cp, top], y, n⟩
    simpa [comm_apply, cp, hom_dif, kosSign] using congrArg (fun g => (m'.π.f s).hom (g ((m.ι.f r).hom x))) (rel J r s e)
  obtain ⟨J, d, -, g⟩ := k.good R R' ap
  exact ⟨J, d, h.hits h' R R' v (t J d) ap g⟩

theorem spread (t : IsTr X Y 𝔐 c γ) (s : Hits X Y 𝔐 θ j c γ) (ap : Apart I I' c) {f : B →+* B'} (l : I ≤ RingHom.ker f) (l' : I' ≤ RingHom.ker f) :
    (∀ T ∈ 𝔐, f (val T) = f (val' T)) ∧ SeesAt X Y 𝔐 f (f ∘ val') j c γ := by
  obtain ⟨m, R, v⟩ := h.res
  obtain ⟨m', R', v'⟩ := h'.res
  have g := s.good h.un m m'
  exact ⟨fun T k => (RingHom.sub_mem_ker_iff f).1 (sup_le l l' (g.val R R' (isCh_cp _ _ t.ch) ap (v T) (v' T) (inter_cp_conj_op m m' t h.un.supp k))),
    sees_of_good R R' v' t h.un.supp g ap l l'⟩
end Pure

theorem Resolves.meet (h : X.Resolves e j I val) (h' : Y.Resolves e j I' val') (un : Unital 𝔐 θ e) (le : 𝔐 ⊆ 𝔐')
    (t : IsTr X Y 𝔐' c γ) (s : Hits X Y 𝔐 θ j c γ) (r : IsRegularLocalRing (B ⧸ I')) {w} (hw : w ∉ I' ⊔ maximalIdeal B ^ 2) (ap : Apart I (I' ⊔ .span {w}) c) :
    IsRegularLocalRing (B ⧸ I ⊔ I') ∧ w ∉ I ⊔ I' ∧ ∀ T ∈ 𝔐', val T - val' T ∈ I ⊔ I' := by
  obtain ⟨m, R, v⟩ := h
  obtain ⟨m', R', v'⟩ := h'
  obtain ⟨x, mem, ind⟩ := ap
  have g := s.good un m m'
  have i : Indep I' x := ind.anti (le_sup_of_le_left le_sup_left)
  have k : I ⊔ I' = I' ⊔ .span (Set.range x) :=
    le_antisymm (sup_le (g.le R R' (isCh_cp _ _ t.ch) mem i) le_sup_left) (sup_le le_sup_right (le_sup_of_le_left (GoodMapLemmas.span_le mem)))
  exact ⟨k ▸ i.regular, fun n => ind.notMem hw (Ideal.mem_sup_left (k ▸ n)),
    fun T k => g.val R R' (isCh_cp _ _ t.ch) ⟨x, mem, i⟩ (v T) (v' T) (inter_cp_conj_op m m' t (fun T k => le (un.supp T k)) k)⟩

end ArtinAllFields.EF.RankInduction₂.Ex.OrdinaryComplexParts
