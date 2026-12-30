import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.NormRelationExpansion
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.FreeLevels
noncomputable section
namespace ArtinSoluble.L.Lead
open Function Filter Groups Lines Expansion
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T U V : Lev K} {Z : Set (Place p)} {𝒢 : Groups K} {B : Base p}
  [B.Over K.toSubgroup] {A R R' ι κ : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [CommRing R] [CommRing R']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Q : ι → Marked p}
  {θ : Sys 𝒢 B A} {x : 𝒢.𝔸 B A S →+* R} {d d' : Finset ι → R}

variable (S Q) in
abbrev plus : Lev K := ⟨S.S ∪ primes K Q, S.level.union (System.isPrimeSet_iUnion _)⟩

theorem le_plus : S.S ⊆ (plus S Q).S := Set.subset_union_left
theorem mem_plus (i) : (Q i).w ∈ (plus S Q).S := System.mem_add i
theorem plus_le (h : S.S ⊆ T.S) (m : ∀ i, (Q i).w ∈ T.S) : (plus S Q).S ⊆ T.S :=
  Set.union_subset h (Set.iUnion_subset fun i => System.prime_subset T.level.stable (m i))

def Exp (x : 𝒢.𝔸 B A S →+* R) (Q : ι → Marked p) (h : S.S ⊆ T.S) (r : 𝒢.𝔸 B A T) (d : Finset ι → R) : Prop :=
  ∃ c, r = form c (fun i => 𝒢.u B A T (Q i).τ - 1) (fun i => 1 - 𝒢.u B A T (Q i).φ) ∧ ∀ J, x (𝒢.lower B A h (c J)) = d J

namespace Exp
variable {h : S.S ⊆ T.S} {r r' : 𝒢.𝔸 B A T} (e : Exp x Q h r d)
include e

theorem add (e' : Exp x Q h r' d') : Exp x Q h (r + r') (d + d') := by
  obtain ⟨c, rfl, e⟩ := e; obtain ⟨c', rfl, e'⟩ := e'
  exact ⟨c + c', by simp [form, add_mul, Finset.sum_add_distrib], by simp [e, e']⟩

theorem mul (a) : Exp x Q h (a * r) (x (𝒢.lower B A h a) • d) := by
  obtain ⟨c, rfl, e⟩ := e
  exact ⟨_, mul_form _ _ _ _, by simp [e]⟩

theorem lower (k : S.S ⊆ U.S) (l : U.S ⊆ T.S) : Exp x Q k (𝒢.lower B A l r) d := by
  obtain ⟨c, rfl, e⟩ := e
  exact ⟨fun J => 𝒢.lower B A l (c J), by simp [map_form], by simp [e]⟩

theorem hasExpansion : HasExpansion (x.comp (𝒢.lower B A h)) r (fun i => 𝒢.u B A T (Q i).τ - 1) (fun i => 1 - 𝒢.u B A T (Q i).φ) d :=
  let ⟨c, a, b⟩ := e; ⟨1, c, by simp, by simp [a], by simp [b]⟩
end Exp

theorem IsArc.lead {h : S.S ⊆ T.S} {F a b r} (f : IsArc Q x h F a b)
    (e : HasExpansion (x.comp (𝒢.lower B A h)) r (fun i => 𝒢.u B A T (Q i).τ - 1) (fun i => 1 - 𝒢.u B A T (Q i).φ) d) :
    Expansion.Lead (Fintype.card ι) (F r) (form d a b) :=
  e.lead F f.const (fun i => ⟨PowerSeries.C (a i), by simp [f.tau, mul_comm], by simp⟩) fun i => ⟨PowerSeries.C (b i), by simp [f.phi, mul_comm], by simp⟩

theorem IsArc.lead_aeval {h : S.S ⊆ T.S} {F a b} (f : IsArc Q x h F a b) (i) {P : Polynomial A} (z : P.eval 1 = 0) :
    Expansion.Lead 1 (F (P.aeval (𝒢.u B A T (Q i).φ))) (b i * x (algebraMap A _ (-P.derivative.eval 1))) := by
  convert Expansion.Lead.eval₂ (P.map (x.comp (algebraMap A _))) (z := 1) (by simp [z]) (a := F (𝒢.u B A T (Q i).φ)) (c := -b i)
    ⟨PowerSeries.C (-b i), by simp [f.phi, mul_comm], by simp⟩ using 1
  · rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]; congr 1; exact RingHom.ext f.alg
  · simp

namespace Sys

def IsLead (θ : Sys 𝒢 B A) (x : 𝒢.𝔸 B A S →+* R) (Q : ι → Marked p) (d : Finset ι → R) : Prop :=
  ∀ (T : Lev K) (h : (plus S Q).S ⊆ T.S), T.S ⊆ θ.Ω → Exp x Q (le_plus.trans h) (θ.Θ T) (x (𝒢.eul B θ.H S (T.S \ (plus S Q).S)) • d)

def lead (θ : Sys 𝒢 B A) (x : 𝒢.𝔸 B A S →+* R) (Q : ι → Marked p) : Finset ι → R := Classical.epsilon (θ.IsLead x Q)

structure Thru (θ : Sys 𝒢 B A) (x : 𝒢.𝔸 B A S →+* R) (Q : ι → Marked p) : Prop where
  norm : θ.Norm S
  eul : IsEul S B θ.H
  new : IsNew K S.S Q
  mem : (plus S Q).S ∪ gen K B ⊆ θ.Ω
  root : ∀ i, (θ.H (Q i).w).eval 1 = 0
  one : ∀ i, x (𝒢.u B A S (Q i).φ) = 1

theorem IsLead.arc (l : θ.IsLead x Q d) (h : (plus S Q).S ⊆ T.S) (o : T.S ⊆ θ.Ω) {F a b} (f : IsArc Q x (le_plus.trans h) F a b) :
    Expansion.Lead (Fintype.card ι) (F (θ.Θ T)) (x (𝒢.eul B θ.H S (T.S \ (plus S Q).S)) * form d a b) := by
  rw [mul_form]; exact f.lead (l T h o).hasExpansion

theorem IsLead.map (l : θ.IsLead x Q d) (f : R →+* R') : θ.IsLead (f.comp x) Q (f ∘ d) :=
  fun T h o => (l T h o).imp fun _ e => ⟨e.1, by simp [e.2]⟩

theorem eul_raise (H : Place p → Polynomial A) (k : S.S ⊆ T.S) (n : ∀ i, (Q i).w ∉ T.S) (h : (plus T Q).S ⊆ U.S) :
    𝒢.eul B H S (U.S \ (plus S Q).S) = 𝒢.lower B A k (𝒢.eul B H T (U.S \ (plus T Q).S)) * 𝒢.eul B H S (T.S \ S.S) := by
  have : Disjoint T.S (primes K Q) := Set.disjoint_iUnion_right.2 fun i => System.disjoint_prime T.level.stable (n i)
  rw [lower_eul _ (ps _ _), eul_tower (T := plus S Q) (U := plus T Q) (Set.union_subset_union_left _ k) h]
  congr 2; ext w; have := this.notMem_of_mem_left (a := w); simp only [Set.mem_diff, Set.mem_union]; tauto

theorem IsLead.raise (l : θ.IsLead x Q d) (k : S.S ⊆ T.S) (n : ∀ i, (Q i).w ∉ T.S) :
    θ.IsLead (x.comp (𝒢.lower B A k)) Q (x (𝒢.eul B θ.H S (T.S \ S.S)) • d) := fun U h o =>
  (l U ((Set.union_subset_union_left _ k).trans h) o).imp fun _ e => ⟨e.1, fun J => by
    rw [RingHom.comp_apply, lower_lower, e.2, eul_raise _ k n h, map_mul, mul_smul]; rfl⟩

namespace Thru
variable (t : θ.Thru x Q)
include t

theorem map (f : R →+* R') : θ.Thru (f.comp x) Q := { t with one := by simp [t.one] }

theorem le : (plus S Q).S ⊆ θ.Ω := Set.subset_union_left.trans t.mem

theorem free (f : Free T U B) (o : T.S ⊆ θ.Ω) : U.S ⊆ θ.Ω := fun _ m => (em _).elim (o ·) fun n => t.mem (.inr (f.gen ⟨m, n⟩))

theorem exists_arc (h : (plus S Q).S ⊆ T.S) (f : Free T U B) (a b : ι → R) : ∃ F, IsArc Q x (le_plus.trans (h.trans f.le)) F a b :=
  Lead.exists_arc f.onto Set.diff_subset t.new (fun i => h (mem_plus i)) _ t.one a b fun i n => (n (f.le (h (mem_plus i)))).elim

theorem exists_exp (h : (plus S Q).S ⊆ T.S) (f : Free T U B) (k : U.S ⊆ V.S) (o : V.S ⊆ θ.Ω) :
    ∃ d, Exp x Q (le_plus.trans (h.trans (f.le.trans k))) (θ.Θ V) d := by
  obtain ⟨c, e⟩ := t.norm.exists_form (le_plus.trans (h.trans (f.le.trans k))) o t.new (fun i => k (f.le (h (mem_plus i)))) fun i =>
    (exists_coord 𝒢 f.onto (Set.diff_subset.trans k) t.new (fun i => h (mem_plus i)) (.inl i) fun i _ => k (f.le (h (mem_plus i)))).imp
      fun _ e => ⟨e.1, fun j n => e.2.1 (.inl j) (by simpa), fun j => e.2.1 (.inr j) (by simp), e.2.2⟩
  have : ∀ i, 1 - 𝒢.u B A V (Q i).φ ∣ (θ.H (Q i).w).aeval (𝒢.u B A V (Q i).φ) := fun i => by
    simpa using (map_dvd (Polynomial.aeval (𝒢.u B A V (Q i).φ)) (Polynomial.dvd_iff_isRoot.2 (t.root i))).neg_left
  choose b hb using this
  exact ⟨_, _, Eq.trans (by simp only [e, hb, Pi.one_apply, mul_one]) (form_mul c _ _ 1 b), fun _ => rfl⟩

theorem isLead : θ.IsLead x Q (θ.lead x Q) := by
  have up {T U V : Lev K} (h : (plus S Q).S ⊆ T.S) (f : Free T U B) (k : U.S ⊆ V.S) (o : V.S ⊆ θ.Ω) {l l' d d'}
      (e : Exp x Q l (θ.Θ U) d) (e' : Exp x Q l' (θ.Θ V) d') : d' = x (𝒢.eul B θ.H S (V.S \ U.S)) • d := form_injective fun a b => by
    obtain ⟨F, hF⟩ := t.exists_arc h f a b
    have := e.mul (𝒢.eul B θ.H U (V.S \ U.S))
    rw [← (t.norm.mono l).lower_eq k o, lower_eul _ (ps _ _)] at this
    exact (hF.lead (e'.lower l k).hasExpansion).unique (hF.lead this.hasExpansion)
  obtain ⟨d, hd⟩ := t.eul.ind (le_plus (Q := Q)) x (fun r => ∃ d : Finset ι → R, ∀ (U : Lev K) c,
      (U.S ⊆ θ.Ω ∧ ∃ (T : Lev K) (l : _), (plus S Q).S ⊆ T.S ∧ Free T U B ∧ Exp x Q l (θ.Θ U) c) → r • c = x (𝒢.eul B θ.H S (U.S \ (plus S Q).S)) • d)
    ⟨0, by simp⟩ (fun _ _ ⟨d, a⟩ ⟨d', b⟩ => ⟨d + d', fun U c h => by rw [add_smul, smul_add, a U c h, b U c h]⟩)
    (fun r _ ⟨d, a⟩ => ⟨r • d, fun U c h => by rw [mul_smul, a U c h, smul_comm]⟩) fun V g => by
      obtain ⟨d, e⟩ := t.exists_exp subset_rfl g subset_rfl (t.free g t.le)
      refine ⟨d, fun U c ⟨o, T, l, h, f, e'⟩ => ?_⟩
      have o' : (add U V.level.toIsPrimeSet).S ⊆ θ.Ω := Set.union_subset o (t.free g t.le)
      obtain ⟨b, r⟩ := t.exists_exp (V := add U V.level.toIsPrimeSet) h f Set.subset_union_left o'
      have := (up h f (by exact Set.subset_union_left) o' e' r).symm.trans (up subset_rfl g (by exact Set.subset_union_right) o' e r)
      let W : Lev K := ⟨U.S ∩ V.S, Set.diff_diff_right_self _ _ ▸ U.level.toIsPrimeSet.diff (ps U V).stable,
        Set.subset_inter U.level.pPlaces_subset V.level.pPlaces_subset⟩
      have w : (plus S Q).S ⊆ W.S := Set.subset_inter (h.trans f.le) g.le
      rw [eul_tower w (V := V) Set.inter_subset_right, eul_tower w (V := U) Set.inter_subset_left]
      simp only [Set.union_diff_left, Set.union_diff_right] at this
      simp only [W, Set.diff_inter_self_eq_diff, Set.diff_self_inter, map_mul, mul_smul]
      rw [smul_comm, this, smul_comm]
  refine Classical.epsilon_spec (p := θ.IsLead x Q) ⟨d, fun T h o => ?_⟩
  have l := le_plus.trans h
  simpa only [map_one, one_mul, one_smul] using (t.eul.mono l).ind subset_rfl (.id _)
    (fun s => Exp x Q l (s * θ.Θ T) (x (𝒢.lower B A l s) • x (𝒢.eul B θ.H S (T.S \ (plus S Q).S)) • d)) ⟨0, by simp [form], by simp⟩
    (fun _ _ a b => by simpa only [add_mul, map_add, add_smul] using a.add b)
    (fun r _ a => by simpa only [mul_assoc, map_mul, mul_smul] using a.mul r) fun U f => by
      obtain ⟨c, e⟩ := t.exists_exp h f subset_rfl (t.free f o)
      rw [RingHom.id_apply, ← (t.norm.mono l).lower_eq f.le (t.free f o), lower_eul _ (ps _ _), ← mul_smul, ← map_mul, ← eul_tower h f.le,
        ← hd U c ⟨t.free f o, T, _, h, f, e⟩, one_smul]
      exact e.lower l f.le

theorem form_eq {a b : ι → R} {r : R} (h : ∀ U (f : Free (plus S Q) U B) F, IsArc Q x (le_plus.trans f.le) F a b →
    Expansion.Lead (Fintype.card ι) (F (θ.Θ U)) (x (𝒢.eul B θ.H S (U.S \ (plus S Q).S)) * r)) : form (θ.lead x Q) a b = r :=
  t.eul.cancel (le_plus (Q := Q)) x 1 fun U f => by
    obtain ⟨F, hF⟩ := t.exists_arc subset_rfl f a b
    simpa only [pow_one] using (t.isLead.arc f.le (t.free f t.le) hF).unique (h U f F hF)

theorem eq (l : θ.IsLead x Q d) : θ.lead x Q = d := form_injective fun _ _ => t.form_eq fun _ f _ => l.arc f.le (t.free f t.le)

theorem lead_map (f : R →+* R') : θ.lead (f.comp x) Q = f ∘ θ.lead x Q := (t.map f).eq (t.isLead.map f)

theorem raise (k : S.S ⊆ T.S) (o : T.S ⊆ θ.Ω) (n : ∀ i, (Q i).w ∉ T.S) : θ.Thru (x.comp (𝒢.lower B A k)) Q :=
  ⟨t.norm.mono k, t.eul.mono k, ⟨t.new.deep, n, t.new.inj⟩, by have := t.mem; simp only [Set.union_subset_iff] at this ⊢; tauto, t.root, by simp [t.one]⟩

theorem lead_raise (k : S.S ⊆ T.S) (o : T.S ⊆ θ.Ω) (n : ∀ i, (Q i).w ∉ T.S) :
    θ.lead (x.comp (𝒢.lower B A k)) Q = x (𝒢.eul B θ.H S (T.S \ S.S)) • θ.lead x Q := (t.raise k o n).eq (t.isLead.raise k n)

theorem comp (e : κ ↪ ι) : θ.Thru x (Q ∘ e) :=
  ⟨t.norm, t.eul, ⟨fun _ => t.new.deep _, fun _ => t.new.not_mem _, fun _ _ g hg r => e.injective (t.new.inj _ _ g hg r)⟩,
    (Set.union_subset_union_left _ (plus_le (T := plus S Q) le_plus fun _ => mem_plus _)).trans t.mem, fun _ => t.root _, fun _ => t.one _⟩

theorem lead_comp (e : κ ↪ ι) (J : Finset κ) : θ.lead x Q (J.map e) =
    (∏ i ∈ (Finset.univ.map e)ᶜ, x (algebraMap A _ (-(θ.H (Q i).w).derivative.eval 1))) * θ.lead x (Q ∘ e) J := by
  refine t.eul.cancel (le_plus (Q := Q)) x 1 fun U f => ?_
  obtain ⟨V, v1, v2, v3, v4⟩ : ∃ V : Lev K, (plus S (Q ∘ e)).S ⊆ V.S ∧ V.S ⊆ U.S ∧ V.S \ (plus S (Q ∘ e)).S = U.S \ (plus S Q).S ∧
      U.S \ V.S = ⋃ i ∈ (Finset.univ.map e)ᶜ, (Q i).w.prime K := by
    have p1 : primes K (Q ∘ e) = ⋃ i ∈ Finset.univ.map e, (Q i).w.prime K := by simp [primes]
    have a : (plus S Q).S = (plus S (Q ∘ e)).S ∪ ⋃ i ∈ (Finset.univ.map e)ᶜ, (Q i).w.prime K := by
      simp only [p1, Set.union_assoc, ← Finset.set_biUnion_union, Finset.union_compl]; simp [primes]
    have b : Disjoint (plus S (Q ∘ e)).S (⋃ i ∈ (Finset.univ.map e)ᶜ, (Q i).w.prime K) := Set.disjoint_iUnion₂_right.2 fun i hi =>
      System.disjoint_prime (plus S (Q ∘ e)).level.stable (·.elim (t.new.not_mem i)
        (p1 ▸ System.notMem_biUnion (v := fun i => (Q i).w) t.new.inj (Finset.mem_compl.1 hi)))
    have c := f.le
    generalize plus S Q = T, plus S (Q ∘ e) = T', (⋃ i ∈ (Finset.univ.map e)ᶜ, (Q i).w.prime K) = Y at a b c
    refine ⟨add T' (ps U T), ?_⟩
    rw [Set.disjoint_left] at b
    clear * - a b c
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> grind
  obtain ⟨F, hF⟩ := Lead.exists_arc f.onto (v3.ge.trans Set.diff_subset) t.new mem_plus (le_plus.trans v1) t.one
    (fun i => if i ∈ J.map e then 1 else 0) (fun i => if i ∈ J.map e then 0 else 1) fun i n => if_neg fun m => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 m
      exact n (v1 (mem_plus (Q := Q ∘ e) j))
  have o := t.free f t.le
  have N := t.norm.mono (le_plus.trans v1)
  have a := t.isLead.arc f.le o (F := F.comp (𝒢.lower B A v2))
    ⟨by simp [hF.const], by simp [hF.alg], fun i => (congrArg F (lower_u _ _)).trans (hF.tau i), fun i => (congrArg F (lower_u _ _)).trans (hF.phi i)⟩
  have b := (Expansion.Lead.prod (Finset.univ.map e)ᶜ fun i _ => hF.lead_aeval i (t.root i)).mul
    ((t.comp e).isLead.arc v1 (v2.trans o) ⟨hF.const, hF.alg, fun j => hF.tau (e j), fun j => hF.phi (e j)⟩)
  rw [RingHom.comp_apply, N.lower_eq v2 o, v4, Groups.eul, N.zero.eul_biUnion (v := fun i => (Q i).w) t.new.inj (fun i => (t.new.deep i).isFrob) _
    fun i hi => (v4.ge (Set.mem_biUnion hi (Place.mem_prime_self _ _))).2] at a
  simp only [map_mul, map_prod, ι_euler, form_indicator] at a
  rw [v3] at b
  simp only [Finset.mem_map', form_indicator] at b
  rw [show ∑ i ∈ (Finset.univ.map e)ᶜ, 1 + Fintype.card κ = Fintype.card ι by simpa using Finset.card_compl_add_card (Finset.univ.map e)] at b
  rw [pow_one, a.unique b, mul_left_comm]
  congr 2
  exact Finset.prod_congr rfl fun i hi => by rw [if_neg fun m => Finset.mem_compl.1 hi (Finset.map_subset_map.2 J.subset_univ m), one_mul]

end Thru
end Sys
end ArtinSoluble.L.Lead
