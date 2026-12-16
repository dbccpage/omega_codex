namespace VerificationStatuses

inductive VerificationStatus
  | UNVERIFIED
  | VERIFIED
  deriving DecidableEq, Repr

def VerificationStatus.isCertified : VerificationStatus → Bool
  | .UNVERIFIED => false
  | .VERIFIED => true

def VerificationStatus.description : VerificationStatus → String
  | .UNVERIFIED => "Proposal uncertified or awaiting verification"
  | .VERIFIED => "Proposal formally verified and certified by gate receipt"

structure Category where
  id : String
  isCertified : Bool
  description : String
  deriving Repr, DecidableEq

def categoryOf : VerificationStatus → Category
  | .UNVERIFIED =>
      { id := "UNVERIFIED"
        isCertified := false
        description := "Proposal uncertified or awaiting verification" }
  | .VERIFIED =>
      { id := "VERIFIED"
        isCertified := true
        description := "Proposal formally verified and certified by gate receipt" }

def verificationStatuses : List Category :=
  [categoryOf .UNVERIFIED, categoryOf .VERIFIED]

theorem unverified_not_certified :
    (VerificationStatus.UNVERIFIED).isCertified = false := rfl

theorem verified_certified :
    (VerificationStatus.VERIFIED).isCertified = true := rfl

theorem certified_iff_verified (s : VerificationStatus) :
    s.isCertified = true ↔ s = .VERIFIED := by
  cases s <;> simp [VerificationStatus.isCertified]

theorem not_certified_iff_unverified (s : VerificationStatus) :
    s.isCertified = false ↔ s = .UNVERIFIED := by
  cases s <;> simp [VerificationStatus.isCertified]

theorem categoryOf_preserves_certification (s : VerificationStatus) :
    (categoryOf s).isCertified = s.isCertified := by
  cases s <;> rfl

theorem verificationStatuses_ids :
    verificationStatuses.map Category.id = ["UNVERIFIED", "VERIFIED"] := rfl

end VerificationStatuses

