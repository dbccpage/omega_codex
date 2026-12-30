import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.RepPoleCriterion
variable {F : Type} [Field F] [NumberField F]

def sumOf {r : ℕ} (f : Fin r → Form F) : RealIsobaricSum F := ⟨r, f, fun _ => 0⟩

theorem sumOf_unitary {r : ℕ} (f : Fin r → Form F) : (sumOf f).Unitary := fun _ => rfl

theorem sumOf_sat {r : ℕ} (f : Fin r → Form F) (a : Fin r → TransferCuspidality.Fam F) (v : Pl F)
    (h : ∀ i, Sat v (f i).φ (a i v)) : (sumOf f).HasIsobaricSatakeParameters v ((∑ i, a i) v) := by
  refine ⟨fun i => a i v, h, ?_⟩
  simp [sumOf, Finset.sum_apply]
  rfl

theorem sat_unique (K : TransferCuspidality.CuspidalityInputs) (f : Form F) (c c' : TransferCuspidality.Fam F) (h : TransferCuspidality.Par f c) (h' : TransferCuspidality.Par f c') : TransferCuspidality.Iso c c' := by
  have u := (K.ops F).2.1
  filter_upwards [h, h'] with v x y using u f v _ _ x y

theorem same_iff (K : TransferCuspidality.CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) {n n' : ℕ} (π : AutomorphicRepresentation.Rep F n) (π' : AutomorphicRepresentation.Rep F n') (f f' : Form F) (a a' : TransferCuspidality.Fam F)
    (u : IsUnitaryCuspidal π) (u' : IsUnitaryCuspidal π') (p : Par π a) (p' : Par π' a') (hf : TransferCuspidality.Par f a) (hf' : TransferCuspidality.Par f' a') :
    Same π π' ↔ ∃ c, TransferCuspidality.Par f c ∧ TransferCuspidality.Par f' c := by
  rw [h0.same n n' π π' a a' u u' p p']
  constructor
  · intro h
    refine ⟨a, hf, ?_⟩
    filter_upwards [hf', h] with v x y
    rw [y]; exact x
  · rintro ⟨c, x, y⟩
    have e1 := sat_unique K f a c hf x
    have e2 := sat_unique K f' a' c hf' y
    filter_upwards [e1, e2] with v s t
    rw [s, t]

end TransferCuspidality.R.RepPoleCriterion
namespace TransferCuspidality.R
open RepPoleCriterion

theorem ePole (K : TransferCuspidality.CuspidalityInputs) (J : TransferCuspidality.JacquetShalikaPoleOrder) (R0 : SatakeFamilyBasics) (R1 : ParameterFamilyComparison) (R3 : UnitarySumMembersCuspidality) : PoleCriterionForAll := by
  intro a0 ε rec hL F _ _
  have h0 : SatakeFamilyBasicsOver F := R0 F
  have h1 : ParameterFamilyComparisonOver rec F := R1 a0 ε rec hL F
  have h3 := R3 a0 ε rec hL F
  refine ⟨?_, ?_⟩
  · intro r r' m m' σ τ S a b hσ hτ
    have hf : ∀ i, ∃ f : Form F, f.n = m i ∧ ∀ v c, (σ i).HasSatakeParameters v c → Sat v f.φ c :=
      fun i => h0.form _ _ (hσ i).1
    have hg : ∀ j, ∃ f : Form F, f.n = m' j ∧ ∀ v c, (τ j).HasSatakeParameters v c → Sat v f.φ c :=
      fun j => h0.form _ _ (hτ j).1
    choose f _ hf using hf
    choose g _ hg using hg
    have cof : ∀ᶠ v in cofinite, v ∉ S := (S.finite_toSet).compl_mem_cofinite
    have pa : ∀ i, Par (σ i) (a i) := fun i => by
      filter_upwards [cof] with v hv using (hσ i).2 v hv
    have pb : ∀ j, Par (τ j) (b j) := fun j => by
      filter_upwards [cof] with v hv using (hτ j).2 v hv
    have qa : ∀ i, TransferCuspidality.Par (f i) (a i) := fun i => by
      filter_upwards [pa i] with v hv using hf i v _ hv
    have qb : ∀ j, TransferCuspidality.Par (g j) (b j) := fun j => by
      filter_upwards [pb j] with v hv using hg j v _ hv
    obtain ⟨L, m1, e1, o1⟩ := J F (sumOf f) (sumOf g) S (∑ i, a i) (∑ j, b j) (sumOf_unitary f) (sumOf_unitary g)
      (fun v hv => ⟨sumOf_sat f a v fun i => hf i v _ ((hσ i).2 v hv),
        sumOf_sat g b v fun j => hg j v _ ((hτ j).2 v hv)⟩)
    refine ⟨L, m1, e1, ?_⟩
    have hc : Set.ncard {p : Fin r × Fin r' | Same (σ p.1) (τ p.2)} =
        Set.ncard {p : Fin r × Fin r' | ∃ c, TransferCuspidality.Par (f p.1) c ∧ TransferCuspidality.Par (g p.2) c} :=
      congrArg Set.ncard (Set.ext fun p =>
        same_iff K h0 _ _ _ _ _ _ (hσ p.1).1 (hτ p.2).1 (pa _) (pb _) (qa _) (qb _))
    rw [hc]
    exact o1
  · intro n r m σ ψ a hψ pa
    have uc : ∀ i, IsUnitaryCuspidal (σ i) := fun i => by
      obtain ⟨⟨φ, hφ, -, -⟩, ex⟩ := hψ
      exact ⟨(hφ i).1, (h0.expo _ _).1 (ex i)⟩
    have hf : ∀ i, ∃ f : Form F, f.n = m i ∧ ∀ v c, (σ i).HasSatakeParameters v c → Sat v f.φ c :=
      fun i => h0.form _ _ (uc i)
    choose f _ hf using hf
    have qa : ∀ i, TransferCuspidality.Par (f i) (a i) := fun i => by
      filter_upwards [pa i] with v hv using hf i v _ hv
    have ev : ∀ᶠ v in cofinite, (sumOf f).HasIsobaricSatakeParameters v ((∑ i, a i) v) := by
      filter_upwards [Filter.eventually_all.2 qa] with v hv using sumOf_sat f a v hv
    obtain ⟨c1, c2, -⟩ := K.jacquetShalikaCriterion₂ F (sumOf f) (∑ i, a i) ev (Or.inl (sumOf_unitary f))
    have c1' : TransferCuspidality.IsCuspidalFamily (∑ i, a i) ↔ r = 1 := c1
    refine ⟨⟨?_, ?_⟩, c1'.symm.trans c2⟩
    · rintro ⟨P, hP⟩
      obtain ⟨p, pp, cp, -⟩ := h0.ex n P hP.1
      have eig := h1.eigS n r m σ ψ a hψ pa
      obtain ⟨-, -, -, -, h⟩ := h3 n ψ (∑ i, a i) ⟨r, m, σ, hψ⟩ eig
      exact c1'.1 ((K.dec F).isoC _ _ ((h P p hP.1 pp).1 hP) cp)
    · exact h1.single n r m σ ψ hψ

theorem eSym (K : TransferCuspidality.CuspidalityInputs) (R0 : SatakeFamilyBasics) (R4 : SingleTransfers) (T : SelfTwistTypeComparison) (SC : TransferCuspidality.SymCrit) (CH : TransferCuspidality.SymChr) : SymmetricPowerCriterionForAll := by
  intro a0 ε rec hL F _ _ adm π u
  obtain ⟨a, pa, ca, ra⟩ := (R0 F).ex 2 π u
  obtain ⟨α, β, e⟩ := (K.l3 F).two a ra
  have pt : Par π (TransferCuspidality.two α β) := by
    filter_upwards [pa, e] with v x y
    rw [← y]; exact x
  obtain ⟨f, pf⟩ : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.two α β) := (K.dec F).isoC _ _ e ca
  obtain ⟨S1, S2, S3, -, -⟩ := SC F adm f α β pf
  obtain ⟨C1, C2, C3, C4⟩ := CH F adm f α β pf
  have D := R4 a0 ε rec hL F adm
  obtain ⟨T1, T2⟩ := T a0 ε rec hL F adm
  have st : SelfTwist π ↔ TransferCuspidality.IsDihedral₂ α β := T1 2 π _ u pt
  obtain ⟨tt, tq, ti⟩ := T2 π α β u pt
  have ex : ∀ k, (∃ P, IsSym rec k π P) ↔ TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k) := fun k => (D.sym π α β k u pt).2.1
  have hc : ∀ k, HasChar rec π k ↔ TransferCuspidality.HasChr α β k := fun k => (D.sym π α β k u pt).2.2
  have hs : {j | 0 < j ∧ HasChar rec π j} = {j | 0 < j ∧ TransferCuspidality.HasChr α β j} :=
    Set.ext fun j => and_congr_right fun _ => hc j
  have S1b := fun k => (S1 k).2.1
  have all : (∀ k, ∃ P, IsSym rec k π P) ↔ ∀ k, TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k) := forall_congr' ex
  have all2 : (∀ k, TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β k)) ↔
      ¬ TransferCuspidality.IsDihedral₂ α β ∧ ¬ TransferCuspidality.IsTetrahedral α β ∧ ¬ TransferCuspidality.IsOctahedral α β ∧ ¬ TransferCuspidality.IsQuasiIcosahedral α β := by
    constructor
    · intro h
      obtain ⟨a1, a2, a3, a4⟩ := (S1b 6).1 (h 6)
      exact ⟨fun d => by have := a1 d; omega, fun d => by have := a2 d; omega,
        fun d => by have := a3 d; omega, fun d => by have := a4 d; omega⟩
    · rintro ⟨a1, a2, a3, a4⟩ k
      exact (S1b k).2 ⟨fun d => absurd d a1, fun d => absurd d a2, fun d => absurd d a3, fun d => absurd d a4⟩
  refine ⟨fun k => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ex k, S1b k, st, tt, tq, ti]
  · rw [all, all2, st, tt, tq, ti]
  · rw [all, ex 6]; exact S2
  · rw [all, S3]; simp only [hc]
  · intro h; rw [hs]; exact C1 (st.1 h)
  · intro h; rw [hs]; exact C2 (tt.1 h)
  · intro h; rw [hs]; exact C3 (tq.1 h)
  · intro h; rw [hs]; exact C4 (ti.1 h)

end TransferCuspidality.R
