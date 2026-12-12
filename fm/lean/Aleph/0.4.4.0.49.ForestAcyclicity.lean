import Computation.TagColouring

/-!
# Aleph.«0.4.4.0.49.ForestAcyclicity»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/ForestAcyclicity.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
`import RationalForest` does not resolve in this package. The declarations that needed it are not a proof of that missing target.
-/

/-! A graph-only forest condition: no edge occurrence has a return walk after
that occurrence is removed. Component roots and paths are reused from DER-192.
No potential, exactness or leaf-peeling order occurs in the hypothesis. -/
namespace LggrForestAcyclicity
open WitnessedDifference
open SignedGraphBalance
open OmegaCodex.Computation.TagColouring

def signed (es : List (Nat × Nat)) : List Edge :=
  es.map (fun e => ⟨e.1,e.2,false⟩)

def Connected (es : List (Nat × Nat)) (a b : Nat) : Prop :=
  ∃ w, OnGraph (signed es) w ∧ walkB a b w=true

def roots (es : List (Nat × Nat)) : Nat → Nat := (forestRP (signed es)).1

theorem roots_edge (es : List (Nat × Nat)) (e : Nat × Nat) (he : e∈es) :
    roots es e.1=roots es e.2 :=
  (forestRP_inv (signed es)).1 ⟨e.1,e.2,false⟩ (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem root_constant_on_walk (sg : List Edge) (rt : Nat → Nat)
    (hc : ∀ e∈sg, rt e.u=rt e.v) (w : List Step) (a b : Nat)
    (hon : OnGraph sg w) (hw : walkB a b w=true) : rt a=rt b := by
  induction w generalizing a with
  | nil => exact congrArg rt (beq_iff_eq.mp hw)
  | cons s t ih =>
    simp only [walkB,Bool.and_eq_true] at hw
    have hs : s.src=a := beq_iff_eq.mp hw.1
    have he := hc s.e (hon s (List.mem_cons_self ..))
    have htail := ih s.dst (fun x hx => hon x (List.mem_cons_of_mem _ hx)) hw.2
    have hstep : rt s.src=rt s.dst := by
      cases s with
      | mk e f => cases f <;> simp only [Step.src,Step.dst] <;> first | exact he | exact he.symm
    exact (congrArg rt hs).symm.trans (hstep.trans htail)

theorem roots_eq_iff_connected (es : List (Nat × Nat)) (a b : Nat) :
    roots es a=roots es b ↔ Connected es a b := by
  let rp := forestRP (signed es)
  have inv := forestRP_inv (signed es)
  constructor
  · intro h
    let w := revW (rp.2 a) ++ rp.2 b
    refine ⟨w,?_,?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with ha | hb
      · exact onGraph_revW _ _ (inv.2 a).1 s ha
      · exact (inv.2 b).1 s hb
    · have ha := walkB_revW _ _ _ (inv.2 a).2
      have hb := (inv.2 b).2
      change rp.1 a=rp.1 b at h
      rw [← h] at hb
      exact walkB_append _ _ a (rp.1 a) b ha hb
  · rintro ⟨w,hon,hw⟩
    exact root_constant_on_walk _ _ inv.1 w a b hon hw

theorem connected_mono {es fs : List (Nat × Nat)} (h : ∀ e∈es, e∈fs)
    {a b : Nat} (hc : Connected es a b) : Connected fs a b := by
  obtain ⟨w,hon,hw⟩ := hc
  refine ⟨w,?_,hw⟩
  intro s hs
  obtain ⟨e,he,eq⟩ := List.mem_map.mp (hon s hs)
  exact List.mem_map.mpr ⟨e,h e he,eq⟩

/-- Each entry retains one distinguished edge occurrence and all other edges.
Repeated equal edge values remain separate occurrences. -/
def cuts : List (Nat × Nat) → List ((Nat × Nat) × List (Nat × Nat))
  | [] => []
  | e::es => (e,es)::(cuts es).map (fun c => (c.1,e::c.2))

theorem cuts_complete (pre : List (Nat × Nat)) (e : Nat × Nat) (post : List (Nat × Nat)) :
    (e,pre++post)∈cuts (pre++e::post) := by
  induction pre with
  | nil => exact List.mem_cons_self ..
  | cons x xs ih =>
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨(e,xs++post),ih,rfl⟩

theorem cuts_sound (es : List (Nat × Nat)) (c : (Nat × Nat) × List (Nat × Nat))
    (hc : c∈cuts es) : ∃ pre post, es=pre++c.1::post ∧ c.2=pre++post := by
  induction es generalizing c with
  | nil => simp [cuts] at hc
  | cons e es ih =>
    rcases List.mem_cons.mp hc with h | h
    · subst c; exact ⟨[],es,rfl,rfl⟩
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      obtain ⟨pre,post,h1,h2⟩ := ih d hd
      exact ⟨e::pre,post,by simp [h1],by simp [h2]⟩

def Acyclic (es : List (Nat × Nat)) : Prop :=
  ∀ c∈cuts es, ¬Connected c.2 c.1.1 c.1.2

theorem acyclic_iff_no_return_walk (es : List (Nat × Nat)) :
    Acyclic es ↔ ∀ pre e post, es=pre++e::post → ¬Connected (pre++post) e.1 e.2 := by
  constructor
  · intro h pre e post he
    subst es; exact h _ (cuts_complete pre e post)
  · intro h c hc
    obtain ⟨pre,post,h1,h2⟩ := cuts_sound es c hc
    rw [h2]; exact h pre c.1 post h1

def acyclicB (es : List (Nat × Nat)) : Bool :=
  (cuts es).all (fun c => !(roots c.2 c.1.1 == roots c.2 c.1.2))

theorem acyclicB_iff (es : List (Nat × Nat)) : acyclicB es=true ↔ Acyclic es := by
  have notBEq (a b : Nat) : (!(a==b))=true ↔ a≠b := by
    constructor
    · intro hb he
      have heq : (a==b)=true := beq_iff_eq.mpr he
      rw [heq] at hb
      exact Bool.noConfusion hb
    · intro h
      rw [beq_eq_false_iff_ne.mpr h]
      rfl
  simp only [acyclicB,List.all_eq_true,notBEq,Acyclic]
  constructor
  · intro h c hc hconn; exact h c hc ((roots_eq_iff_connected _ _ _).mpr hconn)
  · intro h c hc heq; exact h c hc ((roots_eq_iff_connected _ _ _).mp heq)

theorem acyclic_tail (e : Nat × Nat) (es : List (Nat × Nat)) (h : Acyclic (e::es)) :
    Acyclic es := by
  intro c hc hconn
  have hcut : (c.1,e::c.2)∈cuts (e::es) :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  exact h _ hcut (connected_mono (fun x hx => List.mem_cons_of_mem _ hx) hconn)

theorem acyclic_head_roots_ne (e : Nat × Nat) (es : List (Nat × Nat))
    (h : Acyclic (e::es)) : roots es e.1≠roots es e.2 := by
  intro hr
  exact h (e,es) (List.mem_cons_self ..) ((roots_eq_iff_connected es e.1 e.2).mp hr)

theorem shape_member {e : DetectorCarrierCollapse.WEdge} :
    ∀ {es}, e∈es → (e.src,e.tgt)∈DetectorCarrierCollapse.shape es
  | [],h => absurd h (List.not_mem_nil)
  | f::fs,h => by
    rcases List.mem_cons.mp h with rfl | he
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (shape_member he)

/-- Shift the entire target component to satisfy the new edge. On a forest its
source lies in a different component; each old edge receives the same shift at both ends. -/
def potential : List DetectorCarrierCollapse.WEdge → Nat → Int
  | [], _ => 0
  | e::es, v =>
    let p := potential es
    if roots (DetectorCarrierCollapse.shape es) v = roots (DetectorCarrierCollapse.shape es) e.tgt
    then p v + (e.w-(p e.tgt-p e.src)) else p v

theorem acyclic_potential_exact (es : List DetectorCarrierCollapse.WEdge)
    (h : Acyclic (DetectorCarrierCollapse.shape es)) :
    ∀ e∈es, e.w=potential es e.tgt-potential es e.src := by
  induction es with
  | nil => intro e he; simp at he
  | cons f fs ih =>
    have ht := acyclic_tail (f.src,f.tgt) (DetectorCarrierCollapse.shape fs) h
    have hn := acyclic_head_roots_ne (f.src,f.tgt) (DetectorCarrierCollapse.shape fs) h
    change roots (DetectorCarrierCollapse.shape fs) f.src≠roots (DetectorCarrierCollapse.shape fs) f.tgt at hn
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · change e.w =
        (if roots (DetectorCarrierCollapse.shape fs) e.tgt = roots (DetectorCarrierCollapse.shape fs) e.tgt then potential fs e.tgt + (e.w-(potential fs e.tgt-potential fs e.src)) else potential fs e.tgt) -
        (if roots (DetectorCarrierCollapse.shape fs) e.src = roots (DetectorCarrierCollapse.shape fs) e.tgt then potential fs e.src + (e.w-(potential fs e.tgt-potential fs e.src)) else potential fs e.src)
      rw [if_pos rfl,if_neg hn]
      omega
    · have old := ih ht e he
      have hshape := shape_member he
      have hr := roots_edge _ _ hshape
      simp only [potential]
      rw [hr]
      split <;> omega

theorem acyclic_integer_exact (es : List DetectorCarrierCollapse.WEdge)
    (h : Acyclic (DetectorCarrierCollapse.shape es)) : DetectorCarrierCollapse.Exact es :=
  ⟨potential es,acyclic_potential_exact es h⟩

theorem acyclic_rational_exact (es : List LggrRationalForest.Edge)
    (h : Acyclic (LggrRationalForest.shape es)) :
    ∃ p : Nat → FiniteHermitianization.Q, ∀ e∈es, e.value=p e.tgt-p e.src := by
  open LggrMinimaxRecovery LggrRationalForest in
    obtain ⟨d,hd,f,hf⟩ := finite_common_scale (es.map Edge.value)
    have hi : Acyclic (DetectorCarrierCollapse.shape (es.map (encode f))) :=
      (shape_encode es f).symm ▸ h
    obtain ⟨p,hp⟩ := acyclic_integer_exact (es.map (encode f)) hi
    refine ⟨fun v => scaled (p v) d,?_⟩
    intro e he
    have exactInt := hp (encode f e) (List.mem_map.mpr ⟨e,he,rfl⟩)
    have decoded := unscale hd (hf e.value (List.mem_map.mpr ⟨e,he,rfl⟩))
    change scaled (f e.value) d=e.value at decoded
    rw [← decoded,← scaled_sub]
    exact congrArg (fun n => scaled n d) exactInt

theorem loop_rejected (v : Nat) : ¬Acyclic [(v,v)] := by
  intro h
  apply h ((v,v),[]) (List.mem_cons_self ..)
  exact ⟨[],fun _ hm => absurd hm List.not_mem_nil,beq_iff_eq.mpr rfl⟩

theorem parallel_edges_rejected : acyclicB [(0,1),(1,0)]=false := by decide

theorem triangle_rejected : acyclicB [(0,1),(1,2),(2,0)]=false := by decide

theorem unordered_path_is_acyclic_not_peel :
    Acyclic [(1,2),(0,1),(2,3)] ∧ ¬DetectorCarrierCollapse.Peel [(1,2),(0,1),(2,3)] := by
  refine ⟨(acyclicB_iff _).mp (by decide),?_⟩
  intro h
  rcases h.2.1 with h2 | h1
  · exact h2 (Or.inr (Or.inr (Or.inl rfl)))
  · exact h1 (Or.inr (Or.inl rfl))

end LggrForestAcyclicity
#print axioms LggrForestAcyclicity.roots_eq_iff_connected
#print axioms LggrForestAcyclicity.acyclic_iff_no_return_walk
#print axioms LggrForestAcyclicity.acyclicB_iff
#print axioms LggrForestAcyclicity.acyclic_integer_exact
#print axioms LggrForestAcyclicity.acyclic_rational_exact

#print axioms LggrForestAcyclicity.loop_rejected
#print axioms LggrForestAcyclicity.parallel_edges_rejected
#print axioms LggrForestAcyclicity.triangle_rejected
#print axioms LggrForestAcyclicity.unordered_path_is_acyclic_not_peel
