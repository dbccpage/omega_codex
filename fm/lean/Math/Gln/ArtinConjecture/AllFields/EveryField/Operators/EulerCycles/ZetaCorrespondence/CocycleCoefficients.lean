import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.ZetaCorrespondence.NonsmoothFunctions
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.ZetaCorrespondence₂
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (val integralFiniteAdeles₈)
variable {p N : ℕ} [Fact p.Prime] {k K O M W : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing O] [AddCommGroup M] [AddCommGroup W]
  [Module O M] [Module O W] (X : Side p K) {S : Set (Pl K)} {𝒜 : Set (Mat K N N → O)}

variable (N K O) in
def relativeCocycles₂ : Submodule O (List (SubspaceFlagVertex K N) → O) where
  carrier := {c | (∀ t, cob c t = 0) ∧ ∀ t, t = [] ∨ (tits K N).bd t → c t = 0}
  zero_mem' := ⟨fun t => (ArtinSoluble.Z.K.map_cob (0 : O →+ O) 0 t).symm, fun _ _ => rfl⟩
  add_mem' a b := ⟨fun t => by rw [Pi.add_def, ArtinSoluble.Z.K.cob_add, a.1, b.1, add_zero], fun t h => by simp [a.2 t h, b.2 t h]⟩
  smul_mem' r c a := ⟨fun t => (ArtinSoluble.Z.K.map_cob (AddMonoidHom.mulLeft r) c t).symm.trans (by rw [a.1, map_zero]), fun t h => by simp [a.2 t h]⟩

variable (O) in
def rp : Representation O (GeneralLinearOver K N) (relativeCocycles₂ N K O) where
  toFun γ := (LinearMap.funLeft O O (List.map (γ⁻¹ • ·))).restrict fun c h =>
    ⟨fun t => by have := h.1 (t.map (γ⁻¹ • ·)); rwa [ArtinSoluble.Z.K.cob_map] at this, fun t k => h.2 _ (k.imp List.map_eq_nil_iff.2 (Cut.valid_tits.bd_act γ⁻¹ t))⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext c t; exact congrArg c.1 (by simp [mul_smul, comp_def])

variable (p N S) in
abbrev LatticeIdealPair : Type := (GA K N ⧸ Tr.off S (cong p K N)) × IdealsPrimeTo S

variable (S) in
def dvPrincDetRatio : GeneralLinearOver K N × GeneralLinearOver K N →* IdealsPrimeTo S := (dv S).comp (princ.comp (GeneralLinearGroup.det.comp (.fst ..) / GeneralLinearGroup.det.comp (.snd ..)))
def mvQ (γ : GeneralLinearOver K N × GeneralLinearOver K N) : Equiv.Perm (LatticeIdealPair p N S) := .prodCongr (MulAction.toPerm (X.emb γ.1)) (.mulRight (dvPrincDetRatio S γ))
def mv (γ : GeneralLinearOver K N × GeneralLinearOver K N) (z : LatticeIdealPair p N S × Mat K N N) : LatticeIdealPair p N S × Mat K N N := (mvQ X γ z.1, move .univ γ z.2)

theorem mv_eq (γ) (z : LatticeIdealPair p N S × _) : mv X γ z = ((X.emb γ.1 • z.1.1, z.1.2 * dvPrincDetRatio S γ), move .univ γ z.2) := rfl
theorem mv_one (z : LatticeIdealPair p N S × _) : mv X 1 z = z := by simp [mv_eq, MayerVietoris₅.move_one]
theorem mv_mul (γ δ) (z : LatticeIdealPair p N S × _) : mv X (γ * δ) z = mv X γ (mv X δ z) := by simp [mv_eq, MayerVietoris₅.move_mul, mul_smul, mul_assoc, mul_comm (dvPrincDetRatio S γ)]

def IsDetIntegralOff (D : IdealsPrimeTo S) (y : Mat K N N) : Prop := ∀ v ∉ S, val v (D.rep.val * y.det) ≤ 1

variable (p S 𝒜) in
def fns : Submodule O (LatticeIdealPair p N S × Mat K N N → relativeCocycles₂ N K O) where
  carrier := {H | (support (curry H)).Finite ∧ (∀ q t, (fun y => (H (q, y)).1 t) ∈ locs S 𝒜) ∧ support H ⊆ {z | IsDetIntegralOff z.1.2 z.2}}
  zero_mem' := ⟨Set.finite_empty.subset fun _ n => n rfl, fun _ _ => zero_mem (locs S 𝒜), by simp⟩
  add_mem' {H H'} a b := ⟨(a.1.union b.1).subset (support_add (curry H) (curry H')), fun q t => (locs S 𝒜).add_mem (a.2.1 q t) (b.2.1 q t),
    (support_add H H').trans (Set.union_subset a.2.2 b.2.2)⟩
  smul_mem' r H a := ⟨a.1.subset (support_const_smul_subset r (curry H)), fun q t => (locs S 𝒜).smul_mem r (a.2.1 q t), (support_const_smul_subset r H).trans a.2.2⟩

def Bad (r : List (FibreVertex₂ K N × SubspaceFlagVertex K N)) : Prop := (fib K N N).ok (r.map Prod.fst) ∧ ((fib K N N).bd (r.map Prod.fst) ∨ (tits K N).bd (r.map Prod.snd))

variable (S 𝒜) in
def sys : Sys O (GeneralLinearOver K N × GeneralLinearOver K N) (FibreVertex₂ K N × SubspaceFlagVertex K N) (LatticeIdealPair p N S × Mat K N N → relativeCocycles₂ N K O) :=
  ⟨fun γ => Prod.map (γ.1 • ·) (γ.2 • ·), fun γ H z => rp O γ.1 (H (mv X γ⁻¹ z)), fun _ => fns p S 𝒜, fun r => vanish O _ {_z | ¬ Bad r}⟩

variable (𝒜) in
def Stable : Prop := ∀ g g' : GA K N, ∀ α ∈ 𝒜, (fun y => α (g.val * y * g'.val)) ∈ 𝒜

variable (k) in
def back (r : List (FibreVertex₂ K N × SubspaceFlagVertex K N)) : List (MatrixSiteVertex k K N) := r.map fun v => filteredMapsVertex k (pairUp v)

theorem Bad.dead {r : List (FibreVertex₂ K N × SubspaceFlagVertex K N)} (h : Bad r) : (tits K N).bd (r.map forget) ∨ IsDegenerateHomSimplex (back k r) := by
  obtain ⟨F, G, a, b, sh⟩ : ∃ F G : CoordSubspace K N, (F = ⊥ → G ≠ ⊥) ∧ (F = ⊤ → G ≠ ⊤) ∧ ∀ v ∈ r, (F, G) ∈ (pairUp v).fl := by
    obtain ⟨ok, ⟨F, ⟨n, s⟩ | ⟨n, s⟩⟩ | ⟨G, a, b, s⟩⟩ := h
    · exact ⟨F, ⊥, n.elim, fun e => e ▸ n.symm, fun v m => ⟨by rw [finrank_bot]; exact s _ (List.mem_map_of_mem m), .inl rfl⟩⟩
    · exact ⟨F, ⊤, fun e => e ▸ n.symm, n.elim, fun v m => ⟨by rw [finrank_top, Module.finrank_fin_fun]; exact s _ (List.mem_map_of_mem m), .inr (.inl rfl)⟩⟩
    obtain ⟨F, f⟩ := ok (Module.finrank K G) (Submodule.one_le_finrank_iff.2 a) (by simpa using Submodule.finrank_lt b)
    exact ⟨F, G, fun _ => a, fun _ => b, fun v m => ⟨f _ (List.mem_map_of_mem m), .inr (.inr (s _ (List.mem_map_of_mem m)))⟩⟩
  rcases eq_or_ne F ⊤ with rfl | top
  · exact .inr ⟨G, .inl ⟨b rfl, List.forall_mem_map.2 fun v m => (KernelFaces.nilrad_subset_toMV_subset_parab (sh v m)).2⟩⟩
  rcases eq_or_ne F ⊥ with rfl | bot
  · exact .inr ⟨G, .inr ⟨a rfl, List.forall_mem_map.2 fun v m l h => (KernelFaces.nilrad_subset_toMV_subset_parab (sh v m)).1 (by simpa [nilrad, parab] using h)⟩⟩
  exact .inl ⟨F, bot, top, List.forall_mem_map.2 fun v m => ⟨_, (sh v m).1, rfl⟩⟩

variable (b : IdealsPrimeTo S → List (MatrixSiteVertex k K N) → (Mat K N N → O) → M)

variable (𝒜) in
structure IsModuleValuedCorrespondence : Prop where
  lin : ∀ D r, LinOn (locs S 𝒜) (b D r)
  dead : ∀ D r, IsDegenerateHomSimplex r → ∀ h ∈ locs S 𝒜, b D r h = 0
  inv : ∀ D γ r, ∀ h ∈ locs S 𝒜, b (D * dvPrincDetRatio S γ) (r.map (MatrixSiteVertex.act γ)) h = b D r (h ∘ move .univ γ)

def co (g : ℕ) (r : List (FibreVertex₂ K N × SubspaceFlagVertex K N)) (H : LatticeIdealPair p N S × Mat K N N → relativeCocycles₂ N K O) : M :=
  ∑ᶠ q : LatticeIdealPair p N S, b q.2 (back k (r.drop (r.length - (g + 1)))) fun y => (H (q, y)).1 ((r.take (r.length - g)).map forget)

variable {b}

theorem IsModuleValuedCorrespondence.shift (h : IsModuleValuedCorrespondence 𝒜 b) (u : IdealsPrimeTo S) : IsModuleValuedCorrespondence 𝒜 fun D => b (D * u) := ⟨fun _ => h.lin _, fun _ => h.dead _, fun D γ => mul_right_comm D u _ ▸ h.inv _ γ⟩

theorem IsModuleValuedCorrespondence.supp (h : IsModuleValuedCorrespondence 𝒜 b) (H : LatticeIdealPair p N S × Mat K N N → relativeCocycles₂ N K O) (r t) : (support fun q : LatticeIdealPair p N S => b q.2 r fun y => (H (q, y)).1 t) ⊆ support (curry H) :=
  fun q n e => n ((congrArg (fun f : _ → relativeCocycles₂ N K O => b q.2 r fun y => (f y).1 t) e).trans (h.lin _ _).zero)

theorem IsModuleValuedCorrespondence.isCo (h : IsModuleValuedCorrespondence 𝒜 b) (g) : (sys X S 𝒜).IsCo (co b g) where
  nil H := finsum_eq_zero_of_forall_eq_zero fun q => (congrArg _ (funext fun y => (H (q, y)).2.2 _ (.inl (by simp)))).trans (h.lin _ _).zero
  lin r := ⟨fun H a H' c => (finsum_congr fun q : LatticeIdealPair p N S => (h.lin q.2 _).add _ (a.2.1 q _) _ (c.2.1 q _)).trans (finsum_add_distrib (a.1.subset (h.supp H _ _)) (c.1.subset (h.supp H' _ _))),
    fun c H a => (finsum_congr fun q : LatticeIdealPair p N S => (h.lin q.2 _).smul c _ (a.2.1 q _)).trans (smul_finsum' c (a.1.subset (h.supp H _ _))).symm⟩
  null r H a n := finsum_eq_zero_of_forall_eq_zero fun q => by
    by_cases c : Bad r
    swap; · exact by_contra fun k => h.supp H _ _ k (funext fun _ => n _ c)
    rcases c.dead (k := k) with c | c
    · exact (congrArg _ (funext fun y => (H (q, y)).2.2 _ (.inr (Cut.valid_tits.bd_anti (List.map_subset _ (List.take_subset _ _)) c)))).trans (h.lin _ _).zero
    · exact h.dead _ _ (c.anti (List.map_subset _ (List.drop_subset _ _))) _ (a.2.1 q _)
  inv γ r H a a' := (finsum_comp_equiv (mvQ X γ)).symm.trans <| finsum_congr fun q => by
    have e (r : List (FibreVertex₂ K N × SubspaceFlagVertex K N)) : back k (r.map ((sys X S 𝒜).act γ)) = (back k r).map (MatrixSiteVertex.act γ) := by
      simp only [back, List.map_map, comp_def, ← KernelFaces.toMV_movePairVertex_eq_act]; exact List.map_congr_left fun v _ => congrArg _ (Tr.pairUp_act γ v.1 v.2)
    simp only [List.length_map, ← List.map_drop, ← List.map_take, e]
    refine (h.inv q.2 γ _ _ (a'.2.1 _ _)).trans (congrArg _ (funext fun y => ?_))
    change (H (mv X γ⁻¹ (mv X γ (q, y)))).1 (List.map _ (List.map _ _)) = _
    rw [← mv_mul, inv_mul_cancel, mv_one, List.map_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun v _ => inv_smul_eq_iff.2 (Tr.forget_act γ.1 v.1 (γ.2 • v.2) v.2))

variable [NeZero N] (st : Stable 𝒜)
include st

theorem valid : (sys X S 𝒜).Valid where
  act_one _ := Prod.ext (one_smul (GeneralLinearOver K N) _) (one_smul (GeneralLinearOver K N) _)
  act_mul _ _ _ := Prod.ext (mul_smul ..) (mul_smul ..)
  free _ _ e := Prod.ext ((X.isFund N N).valid.free _ _ (congrArg Prod.fst e)) (Cut.valid_tits.free _ _ (congrArg Prod.snd e))
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one _ := by simp only [sys, inv_one, mv_one, Prod.fst_one, map_one]; rfl
  ρ_mul _ _ _ := by simp only [sys, _root_.mul_inv_rev, mv_mul, Prod.fst_mul, map_mul]; rfl
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ le _ n z c := n z fun b => c ⟨(X.isFund N N).valid.admissibleAnti₂ (List.map_subset _ le) b.1,
    b.2.imp ((X.isFund N N).valid.bd_anti (List.map_subset _ le)) (Cut.valid_tits.bd_anti (List.map_subset _ le))⟩
  sub_act γ _ H a := ⟨(a.1.preimage (mvQ X γ⁻¹).injective.injOn).subset fun _ n e => n (funext fun _ => congrArg (rp O γ.1) (congrFun e _)),
    fun q t => translate_mem_locs _ _ (st _ _) (a.2.1 (mvQ X γ⁻¹ q) (t.map (γ.1⁻¹ • ·))), fun z n v hv => by
      refine le_of_eq_of_le ?_ (support_subset_iff.1 a.2.2 (mv X γ⁻¹ z) (fun e => n (congrArg (rp O γ.1) e)) v hv)
      rw [← det_move _ γ⁻¹, map_mul, map_mul]
      exact congrArg (· * _) (val_eq_of_divisor_eq (by rw [map_mul, divisor_rep, divisor_rep]; rfl) hv)⟩
  null_act γ r H n z c := congrArg (rp O γ.1) <| show H _ = 0 from n _ fun b => c <| by
    have := And.intro ((X.isFund N N).valid.admissibleAct γ.1 _ b.1) (b.2.imp ((X.isFund N N).valid.bd_act γ.1 _) (Cut.valid_tits.bd_act γ.2 _))
    simp only [Bad, List.map_map] at this ⊢; exact this

theorem exists_chain (g : ℕ) {n : ℤ} {Z : (sys X S 𝒜).Ch} (deg : Z ∈ DifferentialGrading.X n) : ∃ (I : Type) (_ : Fintype I) (c : I → IdealsPrimeTo S × List (MatrixSiteVertex k K N) × (Mat K N N → O)),
    (∀ i, (c i).2.2 ∈ locs S 𝒜 ∧ ∀ y, (c i).2.2 y ≠ 0 → IsDetIntegralOff (c i).1 y) ∧ ∀ (M : Type) [AddCommGroup M] [Module O M] (b : _ → _ → _ → M), IsModuleValuedCorrespondence 𝒜 b →
      Sys.desc _ (co b (g + 1)) Z = ∑ i, b (c i).1 (c i).2.1 (c i).2.2 ∧
      Sys.desc _ (co b g) (d Z) = -(-1 : ℤ) ^ (n - g).toNat • ∑ i, cob (b (c i).1 · (c i).2.2) (c i).2.1 := by
  have ind (P : (sys X S 𝒜).Ch → Prop) (z : P 0) (add : ∀ x y, P x → P y → P (x + y)) (gen : ∀ r, ∀ H ∈ fns p S 𝒜, (r.length : ℤ) = n + 1 → P (Sys.of _ r H)) : P Z := by
    induction deg using AddSubgroup.closure_induction'' with
    | mem _ h => obtain ⟨r, H, a, l, rfl⟩ := h; exact gen r H a l
    | neg_mem _ h => obtain ⟨r, H, a, l, rfl⟩ := h; exact (congrArg P (((Sys.isCo_of _).lin r).lm.map_neg ⟨H, a⟩)).mp (gen r _ (neg_mem a) l)
    | zero => exact z
    | add _ _ _ _ a b => exact add _ _ a b
  clear deg
  apply ind
  rotate_left
  · exact ⟨Empty, inferInstance, nofun, nofun, fun _ _ _ _ _ => by simp⟩
  · rintro x y ⟨I, _, c, m, h⟩ ⟨I', _, c', m', h'⟩
    exact ⟨I ⊕ I', inferInstance, Sum.elim c c', Sum.forall.2 ⟨m, m'⟩, fun M _ _ b k => by
      simp only [map_add, h M b k, h' M b k, Fintype.sum_sum_type, smul_add, Sum.elim_inl, Sum.elim_inr, and_self]⟩
  intro r H a l
  refine ⟨a.1.toFinset, inferInstance, fun q => (q.1.2, back k (r.drop (r.length - (g + 1 + 1))), fun y => (H (q, y)).1 ((r.take (r.length - (g + 1))).map forget)),
    fun q => ⟨a.2.1 _ _, fun y n => support_subset_iff.1 a.2.2 (q.1, y) fun e => n (congrFun (congrArg Subtype.val e) _)⟩, fun M _ _ b h => ?_⟩
  have e r t := (finsum_eq_sum_of_support_subset_of_finite _ (h.supp H r t) a.1).trans (Finset.sum_coe_sort ..).symm
  rw [(h.isCo X _).desc_of a, (h.isCo X _).desc_d (valid X st) a]
  simp only [co, e, true_and]
  rw [ArtinSoluble.Z.K.cob_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => (CapAux.leibniz g (fun t u => b q.1.2 (back k u) fun y => (H (q, y)).1 (t.map forget))
    (fun u => (congrArg _ (funext fun y => (H (q, y)).2.2 _ (.inl rfl))).trans (h.lin _ _).zero) r).trans ?_
  have z (t : List (FibreVertex₂ K N × SubspaceFlagVertex K N)) : cob (fun t y => (H (q, y)).1 (t.map forget)) t = 0 := funext fun y =>
    (ArtinSoluble.Z.K.map_cob (Pi.evalAddMonoidHom (fun _ => O) y) _ t).trans (by have := (H (q, y)).2.1 (t.map forget); rwa [ArtinSoluble.Z.K.cob_map] at this)
  rw [← (h.lin _ _).apply_cob fun _ _ _ => a.2.1 _ _, z, (h.lin _ _).zero, zero_sub, neg_smul, show (n - g).toNat = r.length - (g + 1) by omega]
  simp only [back, ArtinSoluble.Z.K.cob_map]

end ArtinAllFields.EF.Op.EulerCycleRatio.ZetaCorrespondence₂
