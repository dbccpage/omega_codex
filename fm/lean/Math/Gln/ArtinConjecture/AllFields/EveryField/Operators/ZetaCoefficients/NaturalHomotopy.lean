import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaNaturality
noncomputable section
open scoped Classical
open Matrix
namespace ArtinAllFields.EF.Op.ZetaCoefficients
open Ch

def sgn (R : Type) [CommRing R] (g : ℕ) (n : ℤ) : R := (-1) ^ (n + 2 + g).toNat

open Sys CapAux in
open ArtinSoluble.Z.K (cob_mem) in
theorem cap_htpy {R Γ Γ' I J A B : Type} [CommRing R] [Group Γ] [Group Γ'] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {π : I → J} {g : ℕ} {b c c' : List I → A → B} {q}
    (hb : Φ.IsCap Ψ q π g b) (h : Φ.IsCap Ψ q π (g + 1) c) (h' : Φ.IsCap Ψ q π (g + 1) c') (v : Φ.Valid) (w : Ψ.Valid)
    (e : ∀ s, ∀ t ⊆ s, t.length = g + 2 → ∀ a ∈ Φ.sub s, c t a - c' t a - cob (b · a) t ∈ Ψ.null (s.map π)) {s a} (m : a ∈ Φ.sub s) :
    Φ.cap Ψ π (g + 1) c (Φ.of s a) - Φ.cap Ψ π (g + 1) c' (Φ.of s a) =
      d (Φ.cap Ψ π g b (Φ.scale (sgn R g) (Φ.of s a))) + Φ.cap Ψ π g b (Φ.scale (sgn R g) (d (Φ.of s a))) := by
  have dg (s a) : Φ.of s a ∈ DifferentialGrading.X (s.length - 1) := of_mem (by simp)
  simp only [LinearMap.comp_apply, scale_apply _ (dg s a), scale_apply _ (v.isDifferentialGraded₂.d_mem (dg s a)), map_smul, d_smul, hb.cap_d v w m, h.cap_of v w m,
    h'.cap_of v w m, sgn]
  rw [show ((s.length : ℤ) - 1 + 2 + g).toNat = s.length + g + 1 by omega, show ((s.length : ℤ) - 1 - 1 + 2 + g).toNat = s.length + g by omega]
  rcases faces (g + 1) s with z | ⟨n, l⟩; simp [z, pow_succ]
  have i := List.drop_subset (s.length - (g + 1 + 1)) s
  have x := h.sub s _ i l a m
  have y := h'.sub s _ i l a m
  have := Ψ.isCo_of.comb w (γ := 1) (r := -1) (x := cob (b · a) (s.drop (s.length - (g + 1 + 1))))
    ⟨y, x, _, neg_mem (sub_mem (sub_mem x y) (cob_mem fun t u _ => hb.sub s t (List.Subset.trans u i) (by omega) a m)), neg_mem (e s _ i l a m),
      by rw [w.ρ_one]; module⟩ (List.map_subset π (List.take_subset (s.length - (g + 1)) s))
  rw [w.list_one] at this
  rw [this, show s.length + g = s.length - (g + 1) + g * 2 + 1 by simp at l; omega]
  generalize s.length - (g + 1) = j
  match_scalars <;> ring_nf <;> simp [pow_mul']

open ArtinAllFields.Cx Side Lc
open scoped ArtinAllFields.Cx.Tr
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R W M : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup M] [Module R M] {X : Side p K} {S T T' : Set (Pl K)} {χ : Kˣ →* R} {U₁ U₂ : Subgroup (GA K N)}
  {Φ : Mat K N N → R} {b c c' : Ker N N K R} {la : (Af K)ˣ → R} {Ψ₁ Ψ₂ : OrdinaryCoefficientSystem N K R W} {f : GA K N → W} {s : List (SubspaceFlagVertex K N)}

variable (X S U₁ U₂ Φ b la) in
def trGen (g : ℕ) (Ψ₂ Ψ₁ : OrdinaryCoefficientSystem N K R W) : Ψ₂.Ch →ₗ[R] Ψ₁.Ch := Ψ₂.desc fun s f => X.transfer g b id (X.zetaLattice S U₁) Ψ₁.of s (X.zetaKernel S U₂ Φ la f)

variable (h : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c la)
include h

section
variable (hb : (X.site' (X.zetaShape N S T χ)).IsCochain b) (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁)
include hb k

theorem tr_of (g) (m : f ∈ Ψ₂.sub s) : trGen X S U₁ U₂ Φ b la g Ψ₂ Ψ₁ (Ψ₂.of s f) = X.transfer g b id (X.zetaLattice S U₁) Ψ₁.of s (X.zetaKernel S U₂ Φ la f) :=
  ((h.isTr k).isCo hb Ψ₁.isCo_of).desc_of m

theorem push_natural {Ψ₁' Ψ₂' : OrdinaryCoefficientSystem N K R M} (k' : X.IsPair' S T U₁ U₂ Ψ₂' Ψ₁') (le : T' ⊆ S) {φ} (m₁ : Ψ₁.IsMap Ψ₁' id id (locOp T' φ))
    (m : f ∈ Ψ₂.sub s) (m' : locOp T' φ f ∈ Ψ₂'.sub s) (n : Pt N N K → ℤ) (hn : ∀ a x y, n (a * part T' x, y) = n (a, y))
    {r t : List (FibreVertex₂ K N × SubspaceFlagVertex K N)} (ne : r ≠ []) (ok : (fib K N N).ok (r.map Prod.fst)) (sub : r.map Prod.snd ⊆ s) (ht : t ⊆ r)
    (mem : (fun z => n z • X.zetaKernel S U₂ Φ la f z) ∈ (X.correspondenceSystemOf (X.zetaShape N S T χ) ⊤ Ψ₂ (.id _) id Ψ₁).sub r)
    (mem' : (fun z => n z • X.zetaKernel S U₂ Φ la (locOp T' φ f) z) ∈ (X.correspondenceSystemOf (X.zetaShape N S T χ) ⊤ Ψ₂' (.id _) id Ψ₁').sub r) :
    locOp T' φ (push b t fun z => n z • X.zetaKernel S U₂ Φ la f z) = push b t fun z => n z • X.zetaKernel S U₂ Φ la (locOp T' φ f) z := by
  let L := (m₁.lin (r.map forget) (by simpa)).lm
  have s₁ := (Tr.mem_testsOn_iff_isSch.1 mem.1).1
  have s₂ := (Tr.mem_testsOn_iff_isSch.1 mem'.1).1
  suffices key : ∀ y ∈ Tr.supp X (X.zetaShape N S T χ) id r,
      locOp T' φ (fun a => n (a, y) • X.zetaKernel S U₂ Φ la f (a, y)) = fun a => n (a, y) • X.zetaKernel S U₂ Φ la (locOp T' φ f) (a, y) by
    obtain ⟨x, e⟩ := Tr.integ_mem_of_supp hb (s₁.pair s₂) (M := LinearMap.range ((Submodule.subtype _).prod L)) (t := t.map pairUp) fun y hy =>
      have hy : y ∈ Tr.supp X (X.zetaShape N S T χ) id r := Tr.supp_mono ht (by simpa [Tr.supp] using hy)
      ⟨⟨_, mem.2 y hy⟩, Prod.ext rfl (key y hy)⟩
    have a := integ_map (hb.dist (t.map pairUp) trivial) (s₁.pair s₂) (LinearMap.fst R _ _)
    have a' := integ_map (hb.dist (t.map pairUp) trivial) (s₁.pair s₂) (LinearMap.snd R _ _)
    rw [← e] at a a'
    rw [Tr.push_eq hb (by exact s₁), Tr.push_eq hb (by exact s₂)]
    exact (congrArg _ a).trans a'.symm
  intro y hy
  obtain no | ⟨g, hg⟩ := em' (∃ g, Tr.Rel S y g)
  · simp only [Tr.zker_eq_zero_of_not_rel X no, smul_zero]; exact L.map_zero
  obtain ⟨π, hf⟩ := k.mem m
  obtain ⟨π', hf'⟩ := k'.mem m'
  obtain ⟨ι, _, o, reps⟩ := Tr.exists_reps₂ h.lv₂ hf hf'
  ext a
  let v (i) : Ψ₁.sub (r.map forget) := ⟨_, h.carry_mem k m ok sub hy (x := mix S (g * a, o i)) ((hg.mul a).congr (by simp))⟩
  have hv (i) : L (v i) a = locOp T' φ f (mix S (g * a, o i)) :=
    congrArg φ (by simp [v, Tr.carry, Tr.part_mem_off le, part_part, Set.inter_eq_right.2 le])
  trans L (n (a, y) • ∑ i, Tr.wt X S Φ la a y (mix S (g * a, o i)) • v i) a
  · refine congrArg φ (funext fun x => ?_)
    simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum, Pi.smul_apply, v, Tr.sum_carry_eq_ite_zker X h.1 hf (reps.mono (by simp +contextual)) hg,
      inv_mul_cancel_left, Tr.part_mem_off le, if_true, hn]
  · simp only [map_zsmul, map_sum, map_smul, Pi.smul_apply, Finset.sum_apply, hv, Tr.zetaKernel_eq_sum X h.1 hf' (reps.mono (by simp)) hg]

theorem tr_natural (g) {Ψ₁' Ψ₂' : OrdinaryCoefficientSystem N K R M} (k' : X.IsPair' S T U₁ U₂ Ψ₂' Ψ₁') (le : T' ⊆ S) {φ}
    (m₂ : Ψ₂.IsMap Ψ₂' id id (locOp T' φ)) (m₁ : Ψ₁.IsMap Ψ₁' id id (locOp T' φ)) :
    trGen X S U₁ U₂ Φ b la g Ψ₂' Ψ₁' ∘ₗ Ψ₂.map _ id (locOp T' φ) = Ψ₁.map _ id (locOp T' φ) ∘ₗ trGen X S U₁ U₂ Φ b la g Ψ₂ Ψ₁ := Sys.hom_ext fun s ne f m => by
  have m' := m₂.sub s ne f m
  have fam := (X.isFund N N).1
  rw [List.map_id] at m'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, m₂.map_of m, List.map_id, tr_of h hb k g m, tr_of h hb k' g m']
  refine ((h.isTr k).compare hb m (locOp T' φ) (fun s a m => by rw [m₁.map_of m, List.map_id]) fun u hu t r o mem r' hr => ?_).symm
  by_cases ok : (fib K N N).ok t
  · exact push_natural h hb k k' le m₁ m m' (fun z => X.fund N N (u.map (X.zetaLattice S U₁ · z)) t)
      (by simp [zetaLattice, part_part, (disjoint_compl_left.mono_right le).inter_eq]) o.1 (fam.valid.admissibleAnti₂ o.2.1 ok) o.2.2 (by simpa) mem
      (Ch.Pl.coef_sub (h.isPull k') fam m' hu o).1
  have z {W : Type} [AddCommGroup W] [Module R W] {Ψ₂ Ψ₁ : OrdinaryCoefficientSystem N K R W} (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁) {f} (m : f ∈ Ψ₂.sub s) (r) :
      push b r (Ch.Pl.coef (X.fund N N) (X.zetaLattice S U₁) (X.zetaKernel S U₂ Φ la f) u t) = 0 := by
    have : Ch.Pl.coef (X.fund N N) (X.zetaLattice S U₁) (X.zetaKernel S U₂ Φ la f) u t = 0 := not_not.1 fun n =>
      let ⟨_, a, b⟩ := Ch.Pl.coef_ne n; ok (Ch.Pl.coef_supp (h.isPull k) fam m hu a b).2.2
    rw [this]
    exact funext fun _ => integ_zero (hb.dist _ trivial).empty
  rw [z k m, z k' m', (m₂.lin s ne).zero]

theorem exists_htpy (h' : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c' la) (e : ∀ s U, True → Kron.IsTest (invOn N S) U → (c - c') s U = cob (b · U) s) :
    ∃ H : Ψ₂.Ch →ₗ[R] Ψ₁.Ch, (Deg 1 H ∧ ∀ x, X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ x - X.zetaGen S U₁ U₂ Φ c' la Ψ₂ Ψ₁ x = d (H x) + H (d x)) ∧
      ∀ n, ∀ x ∈ DifferentialGrading.X n, H x = sgn R (dimX K N - 1) (n + dimX K N) • trGen X S U₁ U₂ Φ b la (dimX K N - 1) Ψ₂ Ψ₁ x := by
  have t := h.isTr k
  obtain ⟨P, hP, eq⟩ : ∃ P : Ψ₂.Ch →ₗ[R] (X.correspondenceSystemOf (X.zetaShape N S T χ) ⊤ Ψ₂ (.id _) id Ψ₁).Ch, IsHom (dimX K N) P ∧ ∀ {g b}, (X.site' (X.zetaShape N S T χ)).IsCochain b →
      trGen X S U₁ U₂ Φ b la g Ψ₂ Ψ₁ = (Sys.cap _ Ψ₁ forget g fun r => push b (r.map (Prod.map id id))) ∘ₗ P := ⟨_, t.pull.isHom (X.isFund N N).1, t.eq_comp⟩
  obtain ⟨g, hg⟩ : ∃ g, dimX K N = g + 1 := Nat.exists_eq_add_one_of_ne_zero (by simp [dimX, NeZero.ne])
  rw [show X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ = _ from eq h.ker.1, show X.zetaGen S U₁ U₂ Φ c' la Ψ₂ Ψ₁ = _ from eq h'.ker.1, eq hb]
  rw [hg] at hP ⊢
  refine ⟨(Sys.cap _ Ψ₁ forget g fun r => push b (r.map (Prod.map id id))) ∘ₗ Sys.scale _ (sgn R g) ∘ₗ P, ⟨fun n x m => ?_, fun x => ?_⟩, fun n x m => ?_⟩ <;>
    simp only [LinearMap.comp_apply, Nat.add_sub_cancel]
  · rw [Sys.scale_apply _ (hP.deg m), show n + 1 = n + (g + 1 : ℕ) + -g by omega]
    exact (t.isCap hb).deg t.valid t.target (t.valid.isDifferentialGraded₂.smul_mem _ (hP.deg m))
  · rw [← hP.comm]
    refine Sys.Ch.ind (fun s a m => ?_) (fun x y a b => by simp only [map_add]; rw [add_sub_add_comm, a, b, add_add_add_comm]) (P x)
    refine cap_htpy (t.isCap hb) (t.isCap h.ker.1) (t.isCap h'.ker.1) t.valid t.target (fun s r _ _ a m => ?_) m
    have sch := (Tr.mem_testsOn_iff_isSch.1 m.1).1
    rw [Tr.cob_push hb sch, Tr.push_eq h.ker.1 sch, Tr.push_eq h'.ker.1 sch, ← integ_sub_left (h.ker.dist _ trivial).empty (h'.ker.dist _ trivial).empty sch]
    exact bot_le (a := Ψ₁.null _) (sub_eq_zero.2 (integ_congr sch fun U hU _ => e _ U trivial hU))
  · rw [Sys.scale_apply _ (hP.deg m), map_smul]
end

variable (h' : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c' la) (e : (X.site' (X.zetaShape N S T χ)).IsExact (c - c'))
include h' e

theorem zetaGen_congr (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁) : Htpy R 0 (X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁) (X.zetaGen S U₁ U₂ Φ c' la Ψ₂ Ψ₁) :=
  e.elim fun _ e => (exists_htpy h e.1 k h' e.2).imp fun _ => And.left

theorem zetaGen_congr_nat : NatHtpy (fun C : X.Coef N R T => X.zetaGen S U₁ U₂ Φ c la (X.sys (coef S U₂ C.π) C.A) (X.sys (coef S U₁ C.π) C.A))
    fun _ => X.zetaGen S U₁ U₂ Φ c' la _ _ := by
  obtain ⟨b, hb, e⟩ := e
  choose H a eq using fun C : X.Coef N R T => exists_htpy h hb (.sys C.π C.A C.supp) h' e
  refine ⟨H, fun C C' φ m₂ m₁ => Sys.hom_ext fun s _ f _ => ?_, a⟩
  have m : (X.sys (coef S U₂ C.π) C.A).of s f ∈ DifferentialGrading.X (s.length - 1) := Sys.of_mem (by simp)
  simp only [LinearMap.comp_apply]
  rw [eq C _ _ m, eq C' _ _ ((m₂.isHom X.valid_sys X.valid_sys).deg m), add_zero, map_smul]
  exact congrArg _ (LinearMap.congr_fun (tr_natural h hb (.sys C.π C.A C.supp) _ (.sys C'.π C'.A C'.supp) h.le m₂ m₁) _)

end ArtinAllFields.EF.Op.ZetaCoefficients
