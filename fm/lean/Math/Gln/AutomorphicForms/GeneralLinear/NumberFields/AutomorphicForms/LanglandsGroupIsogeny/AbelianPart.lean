import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.AbelianPieces
import Gln.GaussianModel.Foundations.Hecke.CompactDual

open Subgroup Matrix
open ModelCorollaries.Statement (Rep)
open scoped Classical commutatorElement

noncomputable section
namespace GeneralLinearForms.Unique.AbelP
open FlatP
variable {G : Cpt} {A V : Subgroup G}

def rep {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (η : H →* Circle) (c : Continuous η) : Rep H 1 :=
  mkRep (.refl _) ((scalar (Fin 1)).toMonoidHom.comp (Circle.coeHom.comp η))
    (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_subtype_val.comp c)) fun g => by
      ext i j; simp [Subsingleton.elim i j]; exact (Complex.inv_eq_conj (η g).norm_coe).symm

theorem realised (χ : CircleCharacters V) (c : Continuous χ) {y : CircleCharacters A} (e : ∀ (a : A) (h : V), h.1 = a.1 → χ h = y a) : Realised V y :=
  ⟨1, rep χ c, ⟨one_pos, fun M _ => ⟨M 0 0, by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]⟩⟩, fun a h k => by
    rw [← e a h k, smul_one_eq_diagonal]; rfl⟩

def res (l : A ≤ V) : CircleCharacters V →* CircleCharacters A := .mk' (fun χ => χ.comp (inclusion l)) fun _ _ => rfl

variable (V) in
def cts : Subgroup (CircleCharacters V) where
  carrier := {χ | Continuous χ}
  one_mem' := continuous_const
  mul_mem' a b := Continuous.mul a b
  inv_mem' a := Continuous.inv a

theorem res_mem (l : A ≤ V) {χ} (c : χ ∈ cts V) : res l χ ∈ cts A := Continuous.comp (g := χ) c (continuous_inclusion l)
theorem res_act [A.Normal] [V.Normal] (l : A ≤ V) (g χ) : res l (act g χ) = act g (res l χ) := rfl
theorem act_mem_cts_of_normal [V.Normal] (g : G) {χ} (c : χ ∈ cts V) : act g χ ∈ cts V :=
  Continuous.comp (g := χ) c (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
theorem act_self [V.Normal] {v : G} (m : v ∈ V) (χ : CircleCharacters V) : act v χ = χ := MonoidHom.ext fun a => by
  rw [act_apply, show MulAut.conjNormal v⁻¹ a = (⟨v, m⟩ : V)⁻¹ * a * (⟨v, m⟩ : V)⁻¹⁻¹ from rfl, map_mul, map_mul, map_inv χ _⁻¹, mul_inv_cancel_comm]

theorem G0_le (o : IsOpen (V : Set G)) : G0 G ≤ V := IsClopen.connectedComponent_subset ⟨V.isClosed_of_isOpen o, o⟩ V.one_mem

theorem der_le {χ : CircleCharacters (G0 G)} (c : χ ∈ cts _) : Der G ≤ χ.ker.map (G0 G).subtype := by
  refine topologicalClosure_minimal _ (commutator_le.2 fun x a y b => ⟨⁅(⟨x, a⟩ : G0 G), ⟨y, b⟩⁆, ?_, rfl⟩) ?_
  · show χ _ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  · exact isClosed_connectedComponent.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage c)

theorem fin_iff (h45 : St_centre) (o : IsOpen (V : Set G)) (l : IdentityComponentCentre₂ G ≤ V) {χ} (c : χ ∈ cts V) : IsOfFinOrder χ ↔ res l χ = 1 := by
  have c0 := res_mem (G0_le o) c
  constructor
  · intro f
    obtain ⟨n, p, e⟩ := isOfFinOrder_iff_pow_eq_one.1 f
    have : ConnectedSpace (G0 G) := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have fi : (Set.range (res (G0_le o) χ)).Finite := by
      refine .of_finite_image (f := ((↑) : Circle → ℂ)) ((Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset p, ← Circle.coe_pow, ← MonoidHom.pow_apply, ← map_pow, e, map_one]; rfl
    have := fi.countable.isTotallyDisconnected _ subset_rfl (isPreconnected_range c0)
    exact MonoidHom.ext fun a => this ⟨⟨a, a.2.1⟩, rfl⟩ ⟨1, map_one _⟩
  · intro e
    obtain ⟨-, -, -, s, -, -, r, -⟩ := h45.2 G
    have k : G0 G ≤ χ.ker.map V.subtype := s ▸ sup_le (fun a m => ⟨⟨a, l m⟩, (DFunLike.congr_fun e ⟨a, m⟩ :), rfl⟩)
      ((der_le c0).trans fun _ ⟨a, m, q⟩ => ⟨inclusion (G0_le o) a, m, q⟩)
    obtain ⟨d, π, op, hπ⟩ := r V 1 (rep χ c)
    have : IsOpen (χ.ker : Set V) := isOpen_mono (H₁ := (G0 G ⊔ componentMapKernel π).subgroupOf V) (fun x m => by
      obtain ⟨a, p, b, q, e⟩ := mem_sup_of_normal_right.1 (mem_subgroupOf.1 m)
      obtain ⟨a', p', rfl⟩ := k p
      have : π (a'⁻¹ * x).1 = 1 := by rw [coe_mul, ← e]; simpa using mem_continuousHomKer_iff.1 q
      have := congrArg (fun M => M.1 0 0) (hπ _ this)
      exact (χ.ker.mul_mem_cancel_left (inv_mem p')).1 (Circle.ext this)) (op.preimage continuous_subtype_val)
    have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen o).isCompact
    have := χ.ker.quotient_finite_of_isOpen ‹_›
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨χ.ker.index, Nat.card_pos, MonoidHom.ext fun x => ?_⟩
    rw [MonoidHom.pow_apply, ← map_pow]; exact χ.ker.pow_index_mem x

theorem mem_derived_of_forall_character_eq_one (a : G0 G) (h : ∀ χ ∈ cts (G0 G), χ a = 1) : a.1 ∈ Der G := by
  have : CompactSpace (G0 G) := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : IsClosed ((commutator (G0 G)).topologicalClosure : Set (G0 G)) := isClosed_topologicalClosure _
  have l : (commutator (G0 G)).topologicalClosure ≤ (Der G).subgroupOf _ := topologicalClosure_minimal _
    (commutator_le.2 fun x _ y _ => le_topologicalClosure _ (commutator_mem_commutator x.2 y.2)) ((isClosed_topologicalClosure _).preimage continuous_subtype_val)
  by_contra n
  obtain ⟨χ, e⟩ := GaussianFoundations.HeckeCharacters₂.exists_char (G := TopologicalAbelianization (G0 G)) (a := QuotientGroup.mk a) fun t => n (l ((QuotientGroup.eq_one_iff a).1 t))
  exact e (h (χ.comp (proj _)).toMonoidHom (χ.comp (proj _)).continuous)

end GeneralLinearForms.Unique.AbelP

open GeneralLinearForms.Unique GeneralLinearForms.Unique.AbelP GeneralLinearForms.Unique.FlatP in
theorem GeneralLinearForms.Unique.s_abel (h45 : St_centre) : St_abel := by
  intro G _ ty
  refine ⟨(cts (G0 G)).map (res inf_le_left), ⟨isClosed_connectedComponent.inter (Set.isClosed_centralizer _), le_rfl, ?_, fun s hs => ?_⟩, le_antisymm ?_ ?_⟩
  · rintro _ ⟨χ, c, rfl⟩; exact res_mem _ c
  · choose φ cφ eφ using fun y : s => hs y.1 y.2
    choose W ψ on eψ using fun y : s => (h45.2 G).2.2.2.2.2.2.2 ⟨φ y, cφ y⟩
    obtain ⟨V, nV, c, m, le, o, c2, add, dv, η, cη, e1, e0⟩ := ty (⨅ y, W y) (by rw [coe_iInf]; exact isOpen_iInter_of_finite fun y => (on y).2)
    have l : IdentityComponentCentre₂ G ≤ V := inf_le_left.trans (G0_le o)
    let M : cts V →* Multiplicative ℤ := .mk' (fun y => .ofAdd (m y)) fun x y => (add _ _ x.2 y.2).1
    have wd (χ) (a : χ ∈ cts V) (χ') (b : χ' ∈ cts V) (e : res l χ = res l χ') : m χ = m χ' := by
      have := (fin_iff h45 o l (div_mem a b)).2 (by rw [map_div, e, div_self'])
      have : IsOfFinOrder (M (⟨χ, a⟩ / ⟨χ', b⟩)) := M.isOfFinOrder (by rwa [← (cts V).subtype_injective.isOfFinOrder_iff])
      have := this.eq_one'
      rw [map_div, div_eq_one] at this
      exact this
    choose! up uc ue using fun y (h : y ∈ (cts V).map (res l)) => mem_map.1 h
    have μ (χ) (a : χ ∈ cts V) : m (up (res l χ)) = m χ := wd _ (uc _ ⟨χ, a, rfl⟩) _ a (ue _ ⟨χ, a, rfl⟩)
    have st : Stable ((cts V).map (res l)) := by rintro g _ ⟨χ, a, rfl⟩; exact ⟨_, act_mem_cts_of_normal g a, rfl⟩
    refine ⟨(cts V).map (res l), ?_, fun y h => ?_, st, core o c2 (fun y => m (up y)) st ?_ ?_ ?_ ?_ ?_ ⟨η, cη, rfl⟩ ((μ η cη).trans e1)
      (fun g h => (μ _ (act_mem_cts_of_normal g cη)).trans (e0 g h)) ?_ fun H => realised 1 continuous_const fun _ _ _ => rfl⟩
    · rintro _ ⟨χ, a, rfl⟩; exact ⟨res (G0_le o) χ, res_mem _ a, rfl⟩
    · refine ⟨res (le.trans (iInf_le _ ⟨y, h⟩)) (ψ ⟨y, h⟩).toMonoidHom, res_mem _ (ψ _).continuous, .trans (MonoidHom.ext fun a => ?_) (eφ ⟨y, h⟩)⟩
      exact eψ ⟨y, h⟩ ⟨a, a.2.1⟩ _ rfl
    · rintro _ ⟨χ, a, rfl⟩ n p e
      exact (fin_iff h45 o l a).1 (((fin_iff h45 o l (pow_mem a n)).2 (by rwa [map_pow])).of_pow p.ne')
    · rintro v h _ ⟨χ, a, rfl⟩; rw [← res_act, act_self h]
    · rintro _ ⟨χ, a, rfl⟩ _ ⟨χ', b, rfl⟩
      rw [← map_mul, μ _ (mul_mem a b), μ _ a, μ _ b, (add _ _ a b).1]
    · rintro _ ⟨χ, a, rfl⟩
      rw [← res_act, μ _ (act_mem_cts_of_normal c a), μ _ a, (add _ _ a a).2]
    · rintro _ ⟨χ, a, rfl⟩ n p z
      obtain ⟨ψ, b, f⟩ := dv χ n a p fun g => (μ _ (act_mem_cts_of_normal g a)).symm.trans (z g)
      have := (fin_iff h45 o l (div_mem (pow_mem (show ψ ∈ cts V from b) n) a)).1 f
      exact ⟨_, ⟨ψ, b, rfl⟩, by rwa [map_div, div_eq_one, map_pow] at this⟩
    · rintro _ ⟨χ, a, rfl⟩; exact realised χ a fun x h e => congrArg χ (Subtype.ext e)
  · rintro _ ⟨a, h, rfl⟩
    have := mem_derived_of_forall_character_eq_one (G := G) ⟨a.1, a.2.1⟩ fun χ c => (mem_iInf.1 (mem_iInf.1 h (res inf_le_left χ)) ⟨χ, c, rfl⟩ :)
    exact ⟨a.2, this⟩
  · refine fun a h => ⟨⟨a, h.1⟩, mem_iInf.2 fun _ => mem_iInf.2 ?_, rfl⟩
    rintro ⟨χ, c, rfl⟩
    obtain ⟨b, k, rfl⟩ := der_le c h.2
    exact k
